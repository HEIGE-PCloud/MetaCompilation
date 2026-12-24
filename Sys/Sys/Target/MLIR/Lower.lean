module

public import Sys.ABI
public import MLIR.SSA.Arith
public import Sys.Target.MLIR.Allocation
public import MLIR.SSA.Func
public import MLIR.SSA.SCF
public import MLIR.SSA.Range
public import MLIR.SSA.SIMD

/-! Typed lowering with continuations. Renamings keep earlier registers
available across the bindings emitted for subexpressions. -/
open MetaCompilation.Runtime
open MLIR

namespace Sys
open SSA Var
@[expose] public section

theorem IntKind.valid (kind : IntKind) : 0 < kind.bits ∧ kind.bits < 2^24 := by
  cases kind <;> decide

abbrev Ty.lower : Ty → SSA.Ty
  | .prod a b => .prod a.lower b.lower
  | .int k => .int k.bits k.valid
  | .u32 => word
  | .window _ => MemRef.window
  | .cell | .slice => MemRef.vector
  | .unit | .bool => flag

def Window.view (w : Window) : SSA.View :=
  ⟨w.source.base, [w.count.toNat], w.start, [1]⟩

def encode (t : Target) : {a : Ty} → Value a → SSA.Value t a.lower
  | .prod a b, x => (encode t (a := a) x.1, encode t (a := b) x.2)
  | .int _, x => x
  | .u32, x => x.toBitVec
  | .window _, w => w.view
  | .slice, s => View.vector s.base s.size.toNat
  | .cell, p => View.vector p.base 1
  | .unit, _ => 0
  | .bool, b => if b then 1 else 0

abbrev Ren (Δ Θ : Ctx) := ∀ {a}, Var Δ a → Var Θ a
abbrev Locals (Γ : List Ty) (Δ : Ctx) := ∀ {a}, Var Γ a → Var Δ a.lower

def Locals.rename (env : Locals Γ Δ) (σ : Ren Δ Θ) : Locals Γ Θ :=
  fun v => σ (env v)

def Locals.push (env : Locals Γ Δ) (v : Var Δ a.lower) : Locals (a :: Γ) Δ
  | _, .here => v
  | _, .there i => env i

def Represents (env : Locals Γ Δ) (ρ : Env Γ) (vs : Vals t Δ) : Prop :=
  ∀ {a} (i : Var Γ a), vs.get (env i) = encode t (a := a) (ρ i)

def Preserves (σ : Ren Δ Θ) (vs : Vals t Δ) (ws : Vals t Θ) : Prop :=
  ∀ {a} (i : Var Δ a), ws.get (σ i) = vs.get i

theorem Represents.rename {env : Locals Γ Δ} {σ : Ren Δ Θ} {vs : Vals t Δ}
    (rep : Represents env ρ vs) (keep : Preserves σ vs ws) :
    Represents (env.rename σ) ρ ws :=
  fun i => (keep (env i)).trans (rep i)

theorem Represents.push {env : Locals Γ Δ} {vs : Vals t Δ} {x : Value a} {v : Var Δ a.lower}
    (rep : Represents env ρ vs) (val : vs.get v = encode t (a := a) x) :
    Represents (env.push v) (Env.push ρ x) vs := by
  intro b i
  cases i with
  | here => exact val
  | there i => exact rep i

abbrev Cont (t : Target) (Δ : Ctx) (a : Ty) (O : Ctx) :=
  ∀ {Θ : Ctx}, Ren Δ Θ → Var Θ a.lower → SSA.Block t Θ O World

def Continues (k : Cont t Δ a O) (vs : Vals t Δ) (h : World) (x : Value a)
    (out : Except Fault (Vals t O × World)) : Prop :=
  ∀ {Θ} (σ : Ren Δ Θ) (v : Var Θ a.lower) (ws : Vals t Θ),
    Preserves σ vs ws → ws.get v = encode t (a := a) x → (k σ v).eval ws h = out

def BoolOp.lower : BoolOp → SSA.Op t [flag, flag] [flag] 0 World
  | .and => Arith.binary .band 1
  | .or => Arith.binary .bor 1
  | .xor => Arith.binary .bxor 1
  | .eq => Arith.cmp .eq 1

theorem BoolOp.lower_eval (op : BoolOp) (x y : Bool) (regions) (h : World) :
    (op.lower (t := t)).eval ᵖ[encode t (a := .bool) x, encode t (a := .bool) y] regions h =
      .ok (ᵖ[encode t (a := .bool) (op.eval x y)], h) := by
  cases op <;> cases x <;> cases y <;>
    simp [lower, Arith.cmp, Arith.Comparison.test, Arith.binary, SSA.Op.simple,
      Arith.Binary.apply, encode] <;> rfl

def IntOp.lower : IntOp → Arith.Binary
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .band => .band
  | .bor => .bor
  | .bxor => .bxor

theorem IntOp.lower_eval (op : IntOp) (x y : BitVec w) :
    op.lower.apply x y = .ok (op.eval x y) := by cases op <;> rfl

def IntKind.direction (kind : IntKind) (left : Bool) : Arith.Shift :=
  if left then .left else if kind.signed then .arithmetic else .logical

theorem IntKind.direction_eval (kind : IntKind) (left : Bool) (x y : BitVec kind.bits) :
    (kind.direction left).apply x (y % BitVec.ofNat kind.bits kind.bits) =
      kind.shift left x y := by
  simp only [direction, shift]
  split <;> first | rfl | split <;> rfl

def IntKind.predicate (kind : IntKind) (equal : Bool) : Arith.Comparison :=
  if equal then .eq else if kind.signed then .slt else .ult

theorem IntKind.predicate_eval (kind : IntKind) (equal : Bool) (x y : BitVec kind.bits) :
    (kind.predicate equal).test x y = kind.compare equal x y := by
  simp only [predicate, compare]
  split <;> first | rfl | split <;> rfl

/-- Equal widths only reinterpret the source register. -/
def lowerResize {w : Nat} {src : 0 < w ∧ w < 2^24} (u : Var Δ (.int w src))
    (v : Nat) (dst : 0 < v ∧ v < 2^24) (signed : Bool)
    (k : ∀ {Θ}, Ren Δ Θ → Var Θ (.int v dst) → SSA.Block t Θ O World) :
    SSA.Block t Δ O World :=
  if eq : w = v then k (fun i => i) (by subst v; exact u)
  else .letE (Arith.resize w v signed eq src dst) ᵖ[u] (k there here)

theorem lowerResize_correct {w : Nat} {src : 0 < w ∧ w < 2^24} (u : Var Δ (.int w src))
    (v : Nat) (dst : 0 < v ∧ v < 2^24) (signed : Bool)
    (k : ∀ {Θ}, Ren Δ Θ → Var Θ (.int v dst) → SSA.Block t Θ O World)
    {vs : Vals t Δ} {h : World} {x : BitVec w} (value : vs.get u = x)
    (next : ∀ {Θ} (σ : Ren Δ Θ) (r : Var Θ (.int v dst)) (ws : Vals t Θ),
      Preserves σ vs ws → ws.get r = (if signed then x.signExtend v else x.setWidth v) →
      (k σ r).eval ws h = out) :
    (lowerResize u v dst signed k).eval vs h = out := by
  unfold lowerResize
  split
  · subst v
    apply next (fun i => i) u vs (fun _ => rfl)
    simpa using value
  · simp only [SSA.Block.letE, SSA.Block.eval, Pack.select, value, Arith.resize_eval, Bind.bind, Except.bind]
    exact next there here _ (fun _ => rfl) rfl

def Expr.lower (e : Expr Γ a) (env : Locals Γ Δ) (k : Cont t Δ a O) : SSA.Block t Δ O World :=
  match e with
  | .var v => k (fun i => i) (env v)
  | .integer kind x =>
    .letE (Arith.const kind.bits x kind.valid) ᵖ[] (k there here)
  | .logic op l r =>
    l.lower env fun σ u =>
      r.lower (env.rename σ) fun τ v =>
        .letE op.lower ᵖ[τ u, v] (k (fun i => there (τ (σ i))) here)
  | .negate x =>
    x.lower env fun σ u =>
      .letE (Arith.const 1 1) ᵖ[] <|
      .letE (Arith.binary .bxor 1) ᵖ[there u, here] (k (fun i => there (there (σ i))) here)
  | .intOp (k := kind) op l r =>
    l.lower env fun σ u =>
      r.lower (env.rename σ) fun τ v =>
        .letE (Arith.binary op.lower kind.bits kind.valid) ᵖ[τ u, v] (k (fun i => there (τ (σ i))) here)
  | .intCmp (k := kind) equal l r =>
    l.lower env fun σ u =>
      r.lower (env.rename σ) fun τ v =>
        .letE (Arith.cmp (kind.predicate equal) kind.bits kind.valid) ᵖ[τ u, v]
          (k (fun i => there (τ (σ i))) here)
  | .intShift (k := kind) left l r =>
    l.lower env fun σ u =>
      r.lower (env.rename σ) fun τ v =>
        .letE (Arith.const kind.bits (BitVec.ofNat kind.bits kind.bits) kind.valid) ᵖ[] <|
        .letE (Arith.remu kind.bits kind.valid) ᵖ[there v, here] <|
        .letE (Arith.shift (kind.direction left) kind.bits kind.valid) ᵖ[there (there (τ u)), here]
          (k (fun i => there (there (there (τ (σ i))))) here)
  | .intCast (k := kind) dest x =>
    x.lower env fun σ u => lowerResize u dest.bits dest.valid kind.signed
      fun τ => k (fun i => τ (σ i))
  | .fromWord dest x =>
    x.lower env fun σ u => lowerResize u dest.bits dest.valid false
      fun τ => k (fun i => τ (σ i))
  | .toWord (k := kind) x =>
    x.lower env fun σ u => lowerResize u 32 (by decide) kind.signed
      fun τ => k (fun i => τ (σ i))
  | .const x => .letE (Arith.const 32 x.toBitVec) ᵖ[] (k there here)
  | .unit => .letE (Arith.const 1 0) ᵖ[] (k there here)
  | .pair l r => l.lower env fun σ u =>
    r.lower (env.rename σ) fun τ v => .pair (τ u) v (k (fun i => there (τ (σ i))) here)
  | .fst p => p.lower env fun σ v => .fst v (k (fun i => there (σ i)) here)
  | .snd p => p.lower env fun σ v => .snd v (k (fun i => there (σ i)) here)
  | .singleton c => c.lower env k
  | .bool b => .letE (Arith.const 1 (if b then 1 else 0)) ᵖ[] (k there here)
  | .shl l r =>
    l.lower env fun σ u =>
      r.lower (env.rename σ) fun τ v =>
        .letE (Arith.const 32 32) ᵖ[] <|
        .letE Arith.remWord ᵖ[there v, here] <|
        .letE Arith.shlWord ᵖ[there (there (τ u)), here]
          (k (fun i => there (there (there (τ (σ i))))) here)
  | .shr l r =>
    l.lower env fun σ u =>
      r.lower (env.rename σ) fun τ v =>
        .letE (Arith.const 32 32) ᵖ[] <|
        .letE Arith.remWord ᵖ[there v, here] <|
        .letE Arith.shrWord ᵖ[there (there (τ u)), here]
          (k (fun i => there (there (there (τ (σ i))))) here)
  | .sub l r =>
    l.lower env fun σ u =>
      r.lower (env.rename σ) fun τ v =>
        .letE (Arith.binary .sub 32) ᵖ[τ u, v] (k (fun i => there (τ (σ i))) here)
  | .band l r =>
    l.lower env fun σ u =>
      r.lower (env.rename σ) fun τ v =>
        .letE (Arith.binary .band 32) ᵖ[τ u, v] (k (fun i => there (τ (σ i))) here)
  | .bor l r =>
    l.lower env fun σ u =>
      r.lower (env.rename σ) fun τ v =>
        .letE (Arith.binary .bor 32) ᵖ[τ u, v] (k (fun i => there (τ (σ i))) here)
  | .bxor l r =>
    l.lower env fun σ u =>
      r.lower (env.rename σ) fun τ v =>
        .letE (Arith.binary .bxor 32) ᵖ[τ u, v] (k (fun i => there (τ (σ i))) here)
  | .eq l r =>
    l.lower env fun σ u =>
      r.lower (env.rename σ) fun τ v =>
        .letE (Arith.cmp .eq 32) ᵖ[τ u, v] (k (fun i => there (τ (σ i))) here)
  | .lt l r =>
    l.lower env fun σ u =>
      r.lower (env.rename σ) fun τ v =>
        .letE (Arith.cmp .ult 32) ᵖ[τ u, v] (k (fun i => there (τ (σ i))) here)
  | .add l r =>
    l.lower env fun σ u =>
      r.lower (env.rename σ) fun τ v =>
        .letE (Arith.binary .add 32) ᵖ[τ u, v] (k (fun i => there (τ (σ i))) here)
  | .mul l r =>
    l.lower env fun σ u =>
      r.lower (env.rename σ) fun τ v =>
        .letE (Arith.binary .mul 32) ᵖ[τ u, v] (k (fun i => there (τ (σ i))) here)

theorem Expr.lower_correct (e : Expr Γ a) (env : Locals Γ Δ) (k : Cont t Δ a O)
    (ρ : Env Γ) (vs : Vals t Δ) (h : World) (rep : Represents env ρ vs)
    (next : Continues k vs h (e.eval ρ) out) : (e.lower env k).eval vs h = out := by
  induction e generalizing Δ with
  | var i => exact next (fun j => j) (env i) vs (fun _ => rfl) (rep i)
  | integer kind x => exact next there here (.cons x vs) (fun _ => rfl) rfl
  | logic op l r il ir =>
    rw [lower]
    apply il _ _ _ rep
    intro Θ σ u ws keep left
    apply ir _ _ _ (rep.rename keep)
    intro Ξ τ v zs keep' right
    simp only [SSA.Block.letE, SSA.Block.eval, Pack.select, keep' u, left, right,
      BoolOp.lower_eval, Bind.bind, Except.bind]
    exact next (fun i => there (τ (σ i))) here _ (fun i => (keep' (σ i)).trans (keep i)) rfl
  | negate x ih =>
    rw [lower]
    apply ih _ _ _ rep
    intro Θ σ u ws keep value
    simp only [SSA.Block.letE, SSA.Block.eval, Pack.select, Pack.append, Pack.get, value,
      Arith.const, Arith.binary, SSA.Op.simple, Arith.Binary.apply, Bind.bind, Except.bind,
      pure, Except.pure]
    apply next (fun i => there (there (σ i))) here _ (fun i => keep i)
    simp only [Expr.eval]
    cases x.eval ρ <;> simp [encode, Pack.get]
  | intOp op l r il ir | intCmp op l r il ir =>
    rw [lower]
    apply il _ _ _ rep
    intro Θ σ u ws keep left
    apply ir _ _ _ (rep.rename keep)
    intro Ξ τ v zs keep' right
    simp only [SSA.Block.letE, SSA.Block.eval, Pack.select, keep' u, left, right, encode,
      Arith.binary, Arith.cmp, SSA.Op.simple, IntOp.lower_eval, IntKind.predicate_eval,
      Bind.bind, Except.bind, pure, Except.pure]
    exact next (fun i => there (τ (σ i))) here _ (fun i => (keep' (σ i)).trans (keep i)) rfl
  | @intShift kind dir l r il ir =>
    rw [lower]
    apply il _ _ _ rep
    intro Θ σ u ws keep left
    apply ir _ _ _ (rep.rename keep)
    intro Ξ τ v zs keep' right
    have nz : BitVec.ofNat kind.bits kind.bits ≠ 0 := by cases kind <;> decide
    simp only [SSA.Block.letE, SSA.Block.eval, Pack.select, Pack.append, Pack.get, keep' u,
      left, right, encode, Arith.const, Arith.remu, SSA.Op.simple, ite_eq_right nz,
      Bind.bind, Except.bind]
    erw [Arith.shift_mod (l.eval ρ) (r.eval ρ) _ kind.valid kind.width.2 h]
    rw [IntKind.direction_eval]
    exact next (fun i => there (there (there (τ (σ i))))) here _
      (fun i => (keep' (σ i)).trans (keep i)) rfl
  | intCast _ x ih | fromWord _ x ih | toWord x ih =>
    rw [lower]
    apply ih _ _ _ rep
    intro Θ σ u ws keep value
    apply lowerResize_correct _ _ _ _ _ value
    intro Ξ τ v zs keep' result
    exact next (fun i => τ (σ i)) v zs (fun i => (keep' (σ i)).trans (keep i)) result
  | const x => exact next there here (.cons x.toBitVec vs) (fun _ => rfl) rfl
  | unit => exact next there here (.cons 0 vs) (fun _ => rfl) rfl
  | pair l r il ir =>
    rw [lower]
    apply il _ _ _ rep
    intro Θ σ u ws keep left
    apply ir _ _ _ (rep.rename keep)
    intro Ξ τ v zs keep' right
    rw [SSA.Block.eval, keep' u, left, right]
    exact next (fun i => there (τ (σ i))) here _ (fun i => (keep' (σ i)).trans (keep i)) rfl
  | fst p ih | snd p ih =>
    rw [lower]
    apply ih _ _ _ rep
    intro Θ σ v ws keep value
    rw [SSA.Block.eval, value]
    exact next (fun i => there (σ i)) here _ (fun i => keep i) rfl
  | singleton c ih => exact ih _ _ _ rep next
  | bool b => exact next there here (.cons (if b then 1 else 0) vs) (fun _ => rfl) rfl
  | eq l r il ir | lt l r il ir =>
    rw [lower]
    apply il _ _ _ rep
    intro Θ σ u ws keep left
    apply ir _ _ _ (rep.rename keep)
    intro Ξ τ v zs keep' right
    simp only [SSA.Block.letE, SSA.Block.eval, Pack.select, keep' u, left, right, encode,
      Arith.cmp, SSA.Op.simple, Arith.Comparison.test, Bind.bind, Except.bind]
    apply next (fun i => there (τ (σ i))) here _ (fun i => (keep' (σ i)).trans (keep i))
    simp [Pack.append, Pack.get, encode, Expr.eval, UInt32.toBitVec_inj, UInt32.lt_iff_toNat_lt]
  | shl l r il ir =>
    rw [lower]
    apply il _ _ _ rep
    intro Θ σ u ws keep left
    apply ir _ _ _ (rep.rename keep)
    intro Ξ τ v zs keep' right
    have nz : (32 : Word) ≠ 0 := by decide
    simp only [SSA.Block.letE, SSA.Block.eval, Pack.select, Pack.append, Pack.get, keep' u,
      left, right, encode, Arith.const, Arith.remWord, Arith.remu, SSA.Op.simple, ite_eq_right nz,
      Bind.bind, Except.bind]
    erw [Arith.shlWord_mod (l.eval ρ).toBitVec (r.eval ρ).toBitVec h]
    apply next (fun i => there (there (there (τ (σ i))))) here _
      (fun i => (keep' (σ i)).trans (keep i))
    exact (UInt32.toBitVec_shiftLeft _ _).symm
  | shr l r il ir =>
    rw [lower]
    apply il _ _ _ rep
    intro Θ σ u ws keep left
    apply ir _ _ _ (rep.rename keep)
    intro Ξ τ v zs keep' right
    have nz : (32 : Word) ≠ 0 := by decide
    simp only [SSA.Block.letE, SSA.Block.eval, Pack.select, Pack.append, Pack.get, keep' u,
      left, right, encode, Arith.const, Arith.remWord, Arith.remu, SSA.Op.simple, ite_eq_right nz,
      Bind.bind, Except.bind]
    erw [Arith.shrWord_mod (l.eval ρ).toBitVec (r.eval ρ).toBitVec h]
    apply next (fun i => there (there (there (τ (σ i))))) here _
      (fun i => (keep' (σ i)).trans (keep i))
    exact (UInt32.toBitVec_shiftRight _ _).symm
  | sub l r il ir | add l r il ir | mul l r il ir
  | band l r il ir | bor l r il ir | bxor l r il ir =>
    rw [lower]
    apply il _ _ _ rep
    intro Θ σ u ws keep left
    apply ir _ _ _ (rep.rename keep)
    intro Ξ τ v zs keep' right
    simp only [SSA.Block.letE, SSA.Block.eval, Pack.select, keep' u, left, right, encode,
      Arith.binary, SSA.Op.simple, Arith.Binary.apply, Bind.bind, Except.bind, pure, Except.pure]
    exact next (fun i => there (τ (σ i))) here _ (fun i => (keep' (σ i)).trans (keep i)) rfl

def yieldValue : Cont t Δ a [a.lower] := fun _ v => .ret ᵖ[v]

theorem yieldValue_ok (vs : Vals t Δ) (h : World) (x : Value a) :
    Continues (yieldValue (a := a)) vs h x (.ok (ᵖ[encode t (a := a) x], h)) := by
  intro Θ σ v ws keep eq
  simp only [yieldValue, SSA.Block.eval, Pack.select, eq]

def arguments : {Γ : List Ty} → Locals Γ (Γ.map Ty.lower)
  | _ :: _, _, .here => .here
  | _ :: _, _, .there i => .there (arguments i)

def inputs (t : Target) : {Γ : List Ty} → Env Γ → Vals t (Γ.map Ty.lower)
  | [], _ => .nil
  | _ :: _, ρ => .cons (encode t (ρ .here)) (inputs t (fun i => ρ (.there i)))

theorem inputs_rep (t : Target) (ρ : Env Γ) : Represents arguments ρ (inputs t ρ) := by
  intro a i
  induction i with
  | here => rfl
  | there i ih => exact ih (fun j => ρ (.there j))

def Args.lower (env : Locals Γ Δ) : Args Γ I → Vars Δ (I.map Ty.lower)
  | .nil => .nil
  | .cons v rest => .cons (env v) (rest.lower env)

theorem Args.select (args : Args Γ I) (env : Locals Γ Δ) (vs : Vals t Δ)
    (rep : Represents env ρ vs) :
    vs.select (args.lower env) = inputs t (args.eval ρ) := by
  induction args with
  | nil => rfl
  | cons v rest ih =>
    simp only [lower, Pack.select, rep v, ih]
    rfl

def Locals.iter (env : Locals Γ Δ) :
    Locals (.u32 :: a :: Γ) (Range.Scope Δ a.lower)
  | _, .here => .here
  | _, .there .here => .there (.there .here)
  | _, .there (.there v) => .there (.there (.there (.there (.there (.there (env v))))))

theorem Represents.iter {env : Locals Γ Δ} {vs : Vals t Δ} (rep : Represents env ρ vs)
    (n : Word) (i : Nat) (x : Value a) :
    Represents (Locals.iter (a := a) env) (Env.iter ρ i x)
      (.cons (BitVec.ofNat 32 i) (.cons (BitVec.ofNat 64 i)
        (.cons (encode t (a := a) x) (Range.bounds n vs)))) := by
  intro b v
  cases v with
  | here => rfl
  | there v =>
    cases v with
    | here => rfl
    | there v => exact rep v

def lowerSub (layout : Layout) (base : Var Δ (.memref [none] layout))
    (start count : Var Δ word) (k : Cont t Δ (.window m) O) : SSA.Block t Δ O World :=
  .letE Arith.toIndex ᵖ[start] <|
  .letE Arith.toIndex ᵖ[there count] <|
  .letE (Arith.index 1) ᵖ[] <|
  .letE (onHeap (MemRef.subview layout)) ᵖ[there (there (there base)), there (there here), there here, here]
    (k (fun j => there (there (there (there j)))) here)

def Foreign.op (f : Foreign) : SSA.Op t [word, word] [word] 0 World where
  region := Fin.elim0
  eval := fun ᵖ[x, y] _ h =>
    match f.model (UInt32.ofBitVec x) (UInt32.ofBitVec y) with
    | none => .error .foreignContract
    | some r =>
      let event : Event := ⟨.foreign f.symbol (UInt32.ofBitVec x) (UInt32.ofBitVec y), r⟩
      .ok (ᵖ[r.toBitVec], {h with history := event :: h.history})
  render := fun ᵖ[x, y] _ _ => do
    let decl := "  func.func private @" ++ f.symbol ++ "(i32, i32) -> i32\n"
    unless (← get).imports.contains decl do
      modify fun st => {st with imports := decl :: st.imports}
    return "func.call @" ++ f.symbol ++ "(" ++ x ++ ", " ++ y ++ ") : (i32, i32) -> i32"

/-- Translate the same termination witness as the interpreter uses. -/
def LoopGuard.lower {a : Ty} {body : Program (.u32 :: a :: Γ) a δ} :
    LoopGuard body → Range.Stop a.lower
  | .never => .never
  | .first => .first

theorem LoopGuard.lower_test {a : Ty} {body : Program (.u32 :: a :: Γ) a δ}
    (guard : LoopGuard body) (x : Value a) :
    guard.lower.test (t := t) (encode t (a := a) x) = guard.test x := by
  cases guard with
  | never => rfl
  | first => cases x with | mk flag _ => cases flag <;> rfl

abbrev Program.stop (body : Program (.u32 :: a :: Γ) a δ) := body.loopGuard.lower

abbrev RecOp (t : Target) (Γ : List Ty) (a : Ty) :=
  SSA.Op t (Γ.map Ty.lower) [a.lower] 0 World

def IntKind.divOp (kind : IntKind) (rem : Bool) :
    SSA.Op t [.int kind.bits kind.valid, .int kind.bits kind.valid] [.int kind.bits kind.valid] 0 World :=
  if kind.signed then Arith.signedDiv rem kind.bits kind.valid
  else if rem then Arith.remu kind.bits kind.valid
  else Arith.binary .divu kind.bits kind.valid

theorem IntKind.divOp_eval (kind : IntKind) (rem : Bool) (x y : BitVec kind.bits)
    (nz : y ≠ 0) (fits : ¬ kind.divOverflow x y) (regions) (h : World) :
    (kind.divOp (t := t) rem).eval ᵖ[x, y] regions h =
      .ok (ᵖ[kind.divResult rem x y], h) := by
  revert regions
  unfold divOp divResult
  cases sign : kind.signed
  · cases rem <;> intro regions
    · change (Arith.binary (t := t) .divu kind.bits kind.valid).eval ᵖ[x, y] regions h = _
      simp only [Arith.binary, Arith.Binary.apply, SSA.Op.simple, Bind.bind, Except.bind]
      erw [ite_eq_right nz]
      rfl
    · change (Arith.remu (t := t) kind.bits kind.valid).eval ᵖ[x, y] regions h = _
      simp only [Arith.remu, SSA.Op.simple]
      erw [ite_eq_right nz]
      rfl
  · have safe : ¬ (x = BitVec.intMin kind.bits ∧ y = -1) := fun bad => fits ⟨sign, bad⟩
    intro regions
    change (Arith.signedDiv (t := t) rem kind.bits kind.valid).eval ᵖ[x, y] regions h = _
    simp only [Arith.signedDiv, SSA.Op.simple]
    erw [ite_eq_right nz, ite_eq_right safe]
    rfl

def Program.lower (code : Program Γ a δ) (env : Locals Γ Δ) (k : Cont t Δ a O)
    (self : RecSlot (RecOp t) δ := by exact ()) :
    SSA.Block t Δ O World :=
  match code with
  | .ret x => x.lower env k
  | .bind action body =>
    action.lower env (fun σ x =>
      body.lower (Locals.push (env.rename σ) x) (fun τ y => k (fun i => τ (σ i)) y) self) self
  | .call callee args =>
    .letE (Func.single (callee.lower arguments yieldValue)).call (args.lower env)
      (k there here)
  | .selfCall args => .letE self (args.lower env) (k there here)
  | .recursive depth body args =>
    .letE (SSA.recursiveCall depth (fun op => Func.single (body.lower arguments yieldValue op)))
      (args.lower env) (k there here)
  | .fold count init body => count.lower env fun σ n =>
    init.lower (env.rename σ) fun τ x =>
      Range.loop body.stop (τ n) x
        (body.lower (Locals.iter (Locals.rename (env.rename σ) τ)) yieldValue self)
        (k (fun v => there (there (there (there (τ (σ v)))))) here)
  | .switch tag left right => (Expr.eq tag (.const 0)).lower env fun σ v =>
    .ifE v (left.lower (env.rename σ) yieldValue self) (right.lower (env.rename σ) yieldValue self)
      (k (fun i => there (σ i)) here)
  | .branch test yes no => test.lower env fun σ v =>
    .ifE v (yes.lower (env.rename σ) yieldValue self) (no.lower (env.rename σ) yieldValue self)
      (k (fun i => there (σ i)) here)
  | .length s => s.lower env fun σ v =>
    .letE (Arith.index 0) ᵖ[] <|
    .letE (onHeap (MemRef.dim [none])) ᵖ[there v, here] <|
    .letE Arith.ofIndex ᵖ[here] (k (fun j => there (there (there (σ j)))) here)
  | .get s i => s.lower env fun σ v => i.lower (env.rename σ) fun τ index =>
    .letE Arith.toIndex ᵖ[index] <|
    .letE (onHeap (MemRef.load [none])) ᵖ[there (τ v), here] (k (fun j => there (there (τ (σ j)))) here)
  | .rmw kind s i x => s.lower env fun σ v => i.lower (env.rename σ) fun τ index =>
    x.lower (Locals.rename (env.rename σ) τ) fun υ u =>
      .letE Arith.toIndex ᵖ[υ index] <|
      .letE (onHeap (MemRef.rmw kind)) ᵖ[there u, there (υ (τ v)), here]
        (k (fun j => there (there (υ (τ (σ j))))) here)
  | .set s i x => s.lower env fun σ v => i.lower (env.rename σ) fun τ index =>
    x.lower (Locals.rename (env.rename σ) τ) fun υ u =>
      .letE Arith.toIndex ᵖ[υ index] <|
      .letE (onHeap (MemRef.store [none])) ᵖ[there u, there (υ (τ v)), here] <|
      .letE (Arith.const 1 0) ᵖ[] (k (fun j => there (there (υ (τ (σ j))))) here)
  | .borrow _ s i n => s.lower env fun σ v => i.lower (env.rename σ) fun τ start =>
    n.lower (Locals.rename (env.rename σ) τ) fun υ count =>
      lowerSub .identity (υ (τ v)) (υ start) count (fun ξ => k (fun j => ξ (υ (τ (σ j)))))
  | .reborrow _ w i n => w.lower env fun σ v => i.lower (env.rename σ) fun τ start =>
    n.lower (Locals.rename (env.rename σ) τ) fun υ count =>
      lowerSub .strided (υ (τ v)) (υ start) count (fun ξ => k (fun j => ξ (υ (τ (σ j)))))
  | .width w => w.lower env fun σ v =>
    .letE (Arith.index 0) ᵖ[] <|
    .letE (onHeap (MemRef.dim [none] .strided)) ᵖ[there v, here] <|
    .letE Arith.ofIndex ᵖ[here] (k (fun j => there (there (there (σ j)))) here)
  | .peek w i => w.lower env fun σ v => i.lower (env.rename σ) fun τ index =>
    .letE Arith.toIndex ᵖ[index] <|
    .letE (onHeap (MemRef.load [none] .strided)) ᵖ[there (τ v), here] (k (fun j => there (there (τ (σ j)))) here)
  | .poke w i x => w.lower env fun σ v => i.lower (env.rename σ) fun τ index =>
    x.lower (Locals.rename (env.rename σ) τ) fun υ u =>
      .letE Arith.toIndex ᵖ[υ index] <|
      .letE (onHeap (MemRef.store [none] .strided)) ᵖ[there u, there (υ (τ v)), here] <|
      .letE (Arith.const 1 0) ᵖ[] (k (fun j => there (there (υ (τ (σ j))))) here)
  | .alloc =>
    .letE (Arith.index 1) ᵖ[] <|
    .letE granted ᵖ[here] (k (fun i => there (there i)) here)
  | .attempt n yes no => n.lower env fun σ v =>
    let outer : Locals Γ (flag :: MemRef.vector :: _) := Locals.rename (env.rename σ) (fun i => there (there i))
    .letE tryAllocOp ᵖ[v] <|
    .ifE here (yes.lower (Locals.push outer (there here)) yieldValue self) (no.lower outer yieldValue self)
      (k (fun i => there (there (there (σ i)))) here)
  | .allocSlice n => n.lower env fun σ v =>
    .letE Arith.toIndex ᵖ[v] <|
    .letE granted ᵖ[here] (k (fun i => there (there (σ i))) here)
  | .release c => c.lower env fun σ v =>
    .letE (onHeap MemRef.dealloc) ᵖ[v] <|
    .letE (Arith.const 1 0) ᵖ[] (k (fun i => there (σ i)) here)
  | .dot4 args => .letE (onHeap SIMD.dot.call) (args.lower env) (k there here)
  | .foreign decl l r => l.lower env fun σ u =>
    r.lower (env.rename σ) fun τ v =>
      .letE decl.op ᵖ[τ u, v] (k (fun i => there (τ (σ i))) here)
  | .check _ _ => Expr.unit.lower env k
  | .intDiv (k := kind) rem l r => l.lower env fun σ u =>
    r.lower (env.rename σ) fun τ v =>
      .letE (kind.divOp rem) ᵖ[τ u, v] (k (fun i => there (τ (σ i))) here)
  | .checkedRem l r => l.lower env fun σ u =>
    r.lower (env.rename σ) fun τ v =>
      .letE Arith.remWord ᵖ[τ u, v] (k (fun i => there (τ (σ i))) here)
  | .checkedDiv l r => l.lower env fun σ u =>
    r.lower (env.rename σ) fun τ v =>
      .letE (Arith.binary .divu 32) ᵖ[τ u, v] (k (fun i => there (τ (σ i))) here)

end
end Sys
