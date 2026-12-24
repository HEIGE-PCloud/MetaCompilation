module

public import Sys.Target.MLIR.Window
public import Sys.Target.MLIR.SIMD

open MetaCompilation.Runtime
open MLIR

namespace Sys
open SSA Var
@[expose] public section

theorem Program.fold_correct {body : Program (.u32 :: a :: Γ) a δ} {p : Policy}
    (handler : p.Handler) {exec : RecEval δ} {self : RecSlot (RecOp t) δ}
    (calls : RecFits t (δ := δ) exec) (env : Locals Γ Δ) (ρ : Env Γ) (vs : Vals t Δ) (n : Word)
    (fit : Env.Fits t ρ) (support : body.Supported p t)
    (step : ∀ i (x : Value a) h hist y h' hist', Fits t (a := a) x →
      body.eval handler (Env.iter ρ i x) h hist exec = (hist', .ok (y, h')) →
      (body.lower (Locals.iter env) yieldValue self).eval
        (.cons (BitVec.ofNat 32 i) (.cons (BitVec.ofNat 64 i)
          (.cons (encode t (a := a) x) (Range.bounds n vs)))) (World.ofHandler handler h hist) =
        .ok (ᵖ[encode t (a := a) y], World.ofHandler handler h' hist'))
    (remaining i : Nat) (bound : i + remaining ≤ 2^32) {x y : Value a}
    (initial : Fits t (a := a) x)
    (ok : evalUntil body.loopGuard.test (fun j v heap events => body.eval handler (Env.iter ρ j v) heap events exec)
      remaining i x h hist = (hist', .ok (y, h'))) :
    Range.iterate body.stop (Range.region (body.lower (Locals.iter env) yieldValue self) (Range.bounds n vs))
      remaining i ᵖ[encode t (a := a) x] (World.ofHandler handler h hist) = .ok (ᵖ[encode t (a := a) y], World.ofHandler handler h' hist') := by
  induction remaining generalizing i x h hist with
  | zero => rw [evalUntil] at ok; cases ok; rfl
  | succ rest ih =>
    rw [Range.iterate]
    simp only [Pack.get, Program.stop, LoopGuard.lower_test]
    rw [evalUntil] at ok
    split at ok
    · rename_i stopped
      cases ok
      simp only [stopped, ite_true]
      rfl
    rename_i live
    simp only [live]
    cases e : body.eval handler (Env.iter ρ i x) h hist exec with
    | mk mid result =>
      rw [e] at ok
      rcases result with f | ⟨z, heap⟩
      · cases ok
      have done := step i x h hist z heap mid initial e
      have exact64 : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [Range.region, SSA.Block.letE, SSA.Block.eval, Range.narrow, SSA.Op.simple,
        Pack.select, Pack.append, Pack.get, exact64, Bind.bind, Except.bind, done]
      exact ih (i + 1) (by omega) (body.fits calls support (Env.Fits.iter fit i initial) e) ok

/-- A recursive reference simulates all successful calls, including their effects. -/
def CallSimulates {p : Policy} (t : Target) (handler : p.Handler)
    (run : RecRun Γ a) (op : RecOp t Γ a) : Prop :=
  ∀ ρ h hist x h' hist', Env.Fits t ρ → run ρ h hist = (hist', .ok (x, h')) →
    ∀ regions, op.eval (inputs t ρ) regions (World.ofHandler handler h hist) =
      .ok (ᵖ[encode t (a := a) x], World.ofHandler handler h' hist')

theorem Program.recursive_simulates {p : Policy} (handler : p.Handler)
    (body : Program Γ a (some (Γ, a))) (support : body.Supported p t)
    (step : ∀ (exec : RecRun Γ a) (self : RecOp t Γ a),
      RunFits t exec → CallSimulates t handler exec self →
      ∀ ρ h hist x h' hist', Env.Fits t ρ →
        body.eval handler ρ h hist exec = (hist', .ok (x, h')) →
        (body.lower arguments yieldValue self).eval (inputs t ρ) (World.ofHandler handler h hist) =
          .ok (ᵖ[encode t (a := a) x], World.ofHandler handler h' hist'))
    (depth : Nat) :
    CallSimulates t handler (recursiveEval (fun call env heap events =>
      body.eval handler env heap events call) depth)
      (SSA.recursiveCall depth (fun op => Func.single (body.lower arguments yieldValue op))) := by
  let run := recursiveEval (fun call env heap events => body.eval handler env heap events call)
  let build := fun op : RecOp t Γ a => Func.single (body.lower arguments yieldValue op)
  have fits_all (n : Nat) : RunFits t (run n) := by
    induction n with
    | zero => intro _ _ _ _ _ _ _ bad; cases bad
    | succ m ih =>
      intro ρ h hist x h' hist' fit ok
      exact body.fits (exec := run m) ih support fit ok
  induction depth with
  | zero => intro _ _ _ _ _ _ _ bad; cases bad
  | succ n ih =>
    intro ρ h hist x h' hist' fit ok regions
    have smaller : CallSimulates t handler (run n) (SSA.recursiveRef "" (SSA.recursiveRun build n)) := by
      intro env heap events y heap' events' valid done _
      exact ih _ _ _ _ _ _ valid done (fun k => Fin.elim0 k)
    have done := step _ _ (fits_all n) smaller ρ h hist x h' hist' fit ok
    simp only [SSA.recursiveCall, SSA.recursiveRun, Func.single, Func.eval, Bind.bind, Except.bind]
    erw [done]
    rfl

/-- Each successful source execution is simulated through any enclosing
continuation. The target preserves allocation identities and the full request history. -/
theorem Program.lower_correct (code : Program Γ a δ) {p : Policy} (handler : p.Handler)
    {exec : RecEval δ} {self : RecSlot (RecOp t) δ} (calls : RecFits t (δ := δ) exec)
    (agrees : RecRel (F := RecRun) (G := RecOp t) (fun _ _ => CallSimulates t handler) (δ := δ) exec self)
    (env : Locals Γ Δ) (k : Cont t Δ a O) (ρ : Env Γ) (vs : Vals t Δ)
    (h : Heap) (hist : History) (rep : Represents env ρ vs) (fit : Env.Fits t ρ)
    {x : Value a} {h' : Heap} {hist' : History}
    (support : code.Supported p t) (ok : code.eval handler ρ h hist exec = (hist', .ok (x, h')))
    (next : Continues k vs (World.ofHandler handler h' hist') x out) :
    (code.lower env k self).eval vs (World.ofHandler handler h hist) = out := by
  induction code generalizing Δ O h hist h' hist' with
  | ret e =>
    rw [eval] at ok
    cases ok
    exact e.lower_correct env k ρ vs _ rep next
  | bind action body ia ib =>
    rw [eval] at ok
    cases ea : action.eval handler ρ h hist exec with
    | mk mid r =>
      rw [ea] at ok
      rcases r with f | ⟨a, heap⟩
      · cases ok
      rw [lower]
      apply ia calls agrees _ _ _ _ _ _ rep fit support.1 ea
      intro Θ σ v ws keep value
      apply ib calls agrees _ _ _ _ _ _ (Represents.push (rep.rename keep) value)
        (Env.Fits.push fit (action.fits calls support.1 fit ea)) support.2 ok
      intro Ξ τ w zs keep' result
      exact next (fun i => τ (σ i)) w zs (fun i => (keep' (σ i)).trans (keep i)) result
  | call callee args ih =>
    rw [eval] at ok
    have callee_run := ih (exec := ()) (self := ()) trivial trivial arguments yieldValue (args.eval ρ) _ h hist
      (inputs_rep t _) (args.fits fit) support ok (yieldValue_ok _ _ _)
    simp only [lower, SSA.Block.letE, SSA.Block.eval, args.select env vs rep, Func.call,
      Func.single, Func.eval, callee_run, Bind.bind, Except.bind]
    exact next there here (.cons (encode t x) vs) (fun _ => rfl) rfl
  | selfCall args =>
    rw [eval] at ok
    have sim : CallSimulates t handler _ self := agrees
    have run := sim _ _ _ _ _ _ (args.fits fit) ok
    simp only [lower, SSA.Block.letE, SSA.Block.eval, args.select env vs rep, run, Bind.bind, Except.bind]
    exact next there here (.cons (encode t x) vs) (fun _ => rfl) rfl
  | recursive depth body args ih =>
    rw [eval] at ok
    have sim := recursive_simulates handler body support (fun exec op fitCall sim ρ h hist x h' hist' fit ok =>
      ih (exec := exec) (self := op) fitCall sim arguments yieldValue ρ _ h hist
        (inputs_rep t _) fit support ok (yieldValue_ok _ _ _)) depth
    have run := sim _ _ _ _ _ _ (args.fits fit) ok
    simp only [lower, SSA.Block.letE, SSA.Block.eval, args.select env vs rep, run, Bind.bind, Except.bind]
    exact next there here (.cons (encode t x) vs) (fun _ => rfl) rfl
  | fold count init body ih =>
    rw [eval] at ok
    rw [lower]
    apply Expr.lower_correct _ _ _ _ _ _ rep
    intro Θ σ n ws keep countVal
    apply Expr.lower_correct _ _ _ _ _ _ (rep.rename keep)
    intro Ξ τ x₀ zs keep' initVal
    have locals : Represents (Locals.rename (env.rename σ) τ) ρ zs :=
      Represents.rename (rep.rename keep) keep'
    have run := Program.fold_correct handler (self := self) calls (Locals.rename (env.rename σ) τ) ρ zs (zs.get (τ n)) fit support
      (body := body) (fun i v heap events y h' hist' vf step =>
        ih calls agrees _ _ _ _ _ _ (Represents.iter locals (zs.get (τ n)) i v) (Env.Fits.iter fit i vf) support step (yieldValue_ok _ _ _))
      (count.eval ρ).toNat 0 (by have := (count.eval ρ).toNat_lt; omega) (init.fits fit) ok
    have len : (zs.get (τ n)).toNat = (count.eval ρ).toNat := by
      rw [keep' n, countVal]; rfl
    rw [← len, ← initVal] at run
    rw [Range.eval_loop _ _ _ _ _ _ _ run]
    exact next (fun j => there (there (there (there (τ (σ j)))))) here _
      (fun j => (keep' (σ j)).trans (keep j)) rfl
  | switch tag l r il ir =>
    rw [lower]
    apply Expr.lower_correct _ _ _ _ _ _ rep
    intro Θ σ v ws keep val
    have chosen : (if ws.get v = 1 then l.lower (env.rename σ) yieldValue self
        else r.lower (env.rename σ) yieldValue self).eval ws (World.ofHandler handler h hist) =
        .ok (ᵖ[encode t x], World.ofHandler handler h' hist') := by
      rw [val, encode, Expr.eval, Expr.eval]
      rw [eval] at ok
      split at ok
      · rename_i zero
        simp only [zero, decide_true, ite_true]
        exact il calls agrees _ _ _ _ _ _ (rep.rename keep) fit support.1 ok (yieldValue_ok _ _ _)
      · rename_i nz
        split at ok
        · simp [nz]
          exact ir calls agrees _ _ _ _ _ _ (rep.rename keep) fit support.2 ok (yieldValue_ok _ _ _)
        · cases ok
    rw [SSA.Block.eval_ifE chosen]
    exact next (fun i => there (σ i)) here _ (fun i => keep i) rfl
  | branch test yes no iy ino =>
    rw [lower]
    apply Expr.lower_correct _ _ _ _ _ _ rep
    intro Θ σ v ws keep val
    have chosen : (if ws.get v = 1 then yes.lower (env.rename σ) yieldValue self
        else no.lower (env.rename σ) yieldValue self).eval ws (World.ofHandler handler h hist) =
        .ok (ᵖ[encode t x], World.ofHandler handler h' hist') := by
      rw [val, encode]
      rw [eval] at ok
      cases e : test.eval ρ with
      | true =>
        simp only [e, ite_true] at ok
        exact iy calls agrees _ _ _ _ _ _ (rep.rename keep) fit support.1 ok (yieldValue_ok _ _ _)
      | false =>
        simp only [e, Bool.false_eq_true, ite_false] at ok
        exact ino calls agrees _ _ _ _ _ _ (rep.rename keep) fit support.2 ok (yieldValue_ok _ _ _)
    rw [SSA.Block.eval_ifE chosen]
    exact next (fun i => there (σ i)) here _ (fun i => keep i) rfl
  | length s =>
    rw [eval, Prod.mk.injEq] at ok
    obtain ⟨rfl, ok⟩ := ok
    rw [lower]
    apply Expr.lower_correct _ _ _ _ _ _ rep
    intro Θ σ v ws keep val
    simp only [SSA.Block.letE, SSA.Block.eval, onHeap, World.ofHandler,
      Pure.pure, Except.pure, Arith.index, Arith.ofIndex, SSA.Op.simple,
      Pack.select, Pack.append, Pack.get, val, encode, Slice.dim_ok (s.fits fit) ok,
      Bind.bind, Except.bind, index_exact]
    apply next (fun j => there (there (there (σ j)))) here _ (fun j => keep j)
    exact congrArg UInt32.toBitVec (UInt32.ofNat_toNat (x := x))
  | get s i =>
    rw [eval] at ok
    cases load : (s.eval ρ).load (i.eval ρ) h with
    | error f => rw [load, Result.bind] at ok; cases ok
    | ok pair =>
      rcases pair with ⟨y, heap⟩
      rw [load, Result.bind] at ok
      cases ok
      rw [lower]
      apply Expr.lower_correct _ _ _ _ _ _ rep
      intro Θ σ v ws keep val
      apply Expr.lower_correct _ _ _ _ _ _ (rep.rename keep)
      intro Ξ τ idx zs keep' num
      simp only [SSA.Block.letE, SSA.Block.eval, onHeap, World.ofHandler,
        Pure.pure, Except.pure, Arith.toIndex, SSA.Op.simple, Pack.select,
        Pack.append, Pack.get, keep' v, val, num, encode, UInt32.toNat_toBitVec,
        Slice.load_ok (s.fits fit) load, Bind.bind, Except.bind]
      exact next (fun j => there (there (τ (σ j)))) here _
        (fun j => (keep' (σ j)).trans (keep j)) rfl
  | rmw kind s i e =>
    rw [eval, Prod.mk.injEq] at ok
    obtain ⟨rfl, ok⟩ := ok
    rw [lower]
    apply Expr.lower_correct _ _ _ _ _ _ rep
    intro Θ σ v ws keep val
    apply Expr.lower_correct _ _ _ _ _ _ (rep.rename keep)
    intro Ξ τ idx zs keep' num
    apply Expr.lower_correct _ _ _ _ _ _ (Represents.rename (rep.rename keep) keep')
    intro Λ υ u ls keep'' stored
    simp only [SSA.Block.letE, SSA.Block.eval, onHeap, World.ofHandler,
      Pure.pure, Except.pure, Arith.toIndex, SSA.Op.simple,
      Pack.select, Pack.append, Pack.get, keep'' idx, keep'' (τ v), keep' v, val, num, stored,
      encode, UInt32.toNat_toBitVec, Slice.rmw_ok (s.fits fit) ok, Bind.bind, Except.bind]
    exact next (fun j => there (there (υ (τ (σ j))))) here _
      (fun j => (keep'' (τ (σ j))).trans ((keep' (σ j)).trans (keep j))) rfl
  | set s i e =>
    cases x
    rw [eval, Prod.mk.injEq] at ok
    obtain ⟨rfl, ok⟩ := ok
    rw [lower]
    apply Expr.lower_correct _ _ _ _ _ _ rep
    intro Θ σ v ws keep val
    apply Expr.lower_correct _ _ _ _ _ _ (rep.rename keep)
    intro Ξ τ idx zs keep' num
    apply Expr.lower_correct _ _ _ _ _ _ (Represents.rename (rep.rename keep) keep')
    intro Λ υ u ls keep'' stored
    simp only [SSA.Block.letE, SSA.Block.eval, onHeap, World.ofHandler,
      Pure.pure, Except.pure, Arith.toIndex, Arith.const, SSA.Op.simple,
      Pack.select, Pack.append, Pack.get, keep'' idx, keep'' (τ v), keep' v, val, num, stored,
      encode, UInt32.toNat_toBitVec, Slice.store_ok (s.fits fit) ok, Bind.bind, Except.bind]
    exact next (fun j => there (there (υ (τ (σ j))))) here _
      (fun j => (keep'' (τ (σ j))).trans ((keep' (σ j)).trans (keep j))) rfl
  | borrow m s i n | reborrow m s i n =>
    rw [eval, Prod.mk.injEq] at ok
    obtain ⟨rfl, ok⟩ := ok
    rw [lower]
    apply Expr.lower_correct _ _ _ _ _ _ rep
    intro Θ σ v ws keep val
    apply Expr.lower_correct _ _ _ _ _ _ (rep.rename keep)
    intro Ξ τ idx zs keep' num
    apply Expr.lower_correct _ _ _ _ _ _ (Represents.rename (rep.rename keep) keep')
    intro Λ υ u ls keep'' stored
    simp only [lowerSub, SSA.Block.letE, SSA.Block.eval, onHeap, World.ofHandler,
      Pure.pure, Except.pure, Arith.toIndex, Arith.index, SSA.Op.simple,
      Pack.select, Pack.append, Pack.get, keep'' idx, keep'' (τ v), keep' v, val, num, stored,
      encode, UInt32.toNat_toBitVec, Bind.bind, Except.bind]
    first
    | erw [Window.borrow_ok (s.fits fit) ok]
    | erw [Window.reborrow_ok (s.fits fit) ok]
    exact next (fun j => there (there (there (there (υ (τ (σ j))))))) here _
      (fun j => (keep'' (τ (σ j))).trans ((keep' (σ j)).trans (keep j))) rfl
  | width s =>
    rw [eval, Prod.mk.injEq] at ok
    obtain ⟨rfl, ok⟩ := ok
    rw [lower]
    apply Expr.lower_correct _ _ _ _ _ _ rep
    intro Θ σ v ws keep val
    simp only [SSA.Block.letE, SSA.Block.eval, onHeap, World.ofHandler,
      Pure.pure, Except.pure, Arith.index, Arith.ofIndex, SSA.Op.simple,
      Pack.select, Pack.append, Pack.get, val, encode, Window.dim_ok (s.fits fit) ok,
      Bind.bind, Except.bind, index_exact]
    apply next (fun j => there (there (there (σ j)))) here _ (fun j => keep j)
    exact congrArg UInt32.toBitVec (UInt32.ofNat_toNat (x := x))
  | peek s i =>
    rw [eval] at ok
    cases load : (s.eval ρ).load (i.eval ρ) h with
    | error f => rw [load, Result.bind] at ok; cases ok
    | ok pair =>
      rcases pair with ⟨y, heap⟩
      rw [load, Result.bind] at ok
      cases ok
      rw [lower]
      apply Expr.lower_correct _ _ _ _ _ _ rep
      intro Θ σ v ws keep val
      apply Expr.lower_correct _ _ _ _ _ _ (rep.rename keep)
      intro Ξ τ idx zs keep' num
      simp only [SSA.Block.letE, SSA.Block.eval, onHeap, World.ofHandler,
        Pure.pure, Except.pure, Arith.toIndex, SSA.Op.simple, Pack.select,
        Pack.append, Pack.get, keep' v, val, num, encode, UInt32.toNat_toBitVec,
        Window.load_ok (s.fits fit) load, Bind.bind, Except.bind]
      exact next (fun j => there (there (τ (σ j)))) here _
        (fun j => (keep' (σ j)).trans (keep j)) rfl
  | poke s i e =>
    cases x
    rw [eval, Prod.mk.injEq] at ok
    obtain ⟨rfl, ok⟩ := ok
    rw [lower]
    apply Expr.lower_correct _ _ _ _ _ _ rep
    intro Θ σ v ws keep val
    apply Expr.lower_correct _ _ _ _ _ _ (rep.rename keep)
    intro Ξ τ idx zs keep' num
    apply Expr.lower_correct _ _ _ _ _ _ (Represents.rename (rep.rename keep) keep')
    intro Λ υ u ls keep'' stored
    simp only [SSA.Block.letE, SSA.Block.eval, onHeap, World.ofHandler,
      Pure.pure, Except.pure, Arith.toIndex, Arith.const, SSA.Op.simple,
      Pack.select, Pack.append, Pack.get, keep'' idx, keep'' (τ v), keep' v, val, num, stored,
      encode, UInt32.toNat_toBitVec, Window.store_ok (s.fits fit) ok, Bind.bind, Except.bind]
    exact next (fun j => there (there (υ (τ (σ j))))) here _
      (fun j => (keep'' (τ (σ j))).trans ((keep' (σ j)).trans (keep j))) rfl
  | release c =>
    cases x
    rw [eval, Prod.mk.injEq] at ok
    obtain ⟨rfl, ok⟩ := ok
    rw [lower]
    apply Expr.lower_correct _ _ _ _ _ _ rep
    intro Θ σ v ws keep val
    simp only [SSA.Block.letE, SSA.Block.eval, onHeap, World.ofHandler,
      Pure.pure, Except.pure, Arith.const, SSA.Op.simple, Pack.select,
      Pack.append, val, encode, Slice.release_ok (c.fits fit) ok, Bind.bind, Except.bind]
    exact next (fun i => there (σ i)) here _ (fun i => keep i) rfl
  | attempt n yes no iy ino =>
    rw [lower]
    apply Expr.lower_correct _ _ _ _ _ _ rep
    intro Θ σ v ws keep val
    let count := n.eval ρ
    let s : Slice := ⟨⟨h.size⟩, count⟩
    let outer : Locals _ (flag :: MemRef.vector :: Θ) :=
      Locals.rename (env.rename σ) (fun i => there (there i))
    have locals (b : BitVec 1) (buf : View) :
        Represents outer ρ (.cons b (.cons buf ws)) :=
      fun i => (keep (env i)).trans (rep i)
    simp only [eval] at ok
    split at ok
    · rename_i grant
      have permit := (handler hist (.allocate count)).property
      rw [grant] at permit
      have size := support.1.1 hist _ permit
      have run := iy calls agrees (Locals.push outer (there here)) yieldValue _ _ _ _
        (Represents.push (locals 1 (encode t (a := .slice) s)) rfl)
        (Env.Fits.push (a := .slice) (x := s) fit size) support.2.1 ok (yieldValue_ok _ _ _)
      simp only [grant] at run
      unfold count at size
      simp only [SSA.Block.letE, SSA.Block.ifE, SSA.Block.eval, Pack.select, Pack.append,
        Pack.get, val, encode, tryAllocOp, World.ofHandler, UInt32.ofBitVec_toBitVec, grant,
        size, ite_true, Bind.bind, Except.bind, SCF.choose]
      erw [run]
      exact next (fun i => there (there (there (σ i)))) here _ (fun i => keep i) rfl
    · rename_i deny
      have run := ino calls agrees outer yieldValue _ _ _ _ (locals 0 (View.vector ⟨h.size⟩ 0))
        fit support.2.2 ok (yieldValue_ok _ _ _)
      simp only [Bool.not_eq_true _ |>.mp deny] at run
      simp only [SSA.Block.letE, SSA.Block.ifE, SSA.Block.eval, Pack.select, Pack.append,
        Pack.get, val, encode, tryAllocOp, World.ofHandler, UInt32.ofBitVec_toBitVec, deny,
        Bool.false_eq_true, ite_false, Bind.bind, Except.bind, SCF.choose, show (0 : BitVec 1) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide]
      erw [run]
      exact next (fun i => there (there (there (σ i)))) here _ (fun i => keep i) rfl
  | allocSlice n =>
    have bound := (Program.allocSlice n).fits calls support fit ok
    simp only [eval] at ok
    split at ok
    · rename_i grant
      cases ok
      simp only [grant] at next
      rw [lower]
      apply Expr.lower_correct _ _ _ _ _ _ rep
      intro Θ σ v ws keep val
      simp only [SSA.Block.letE, SSA.Block.eval, granted, World.ofHandler,
        Pure.pure, Except.pure, Arith.toIndex, SSA.Op.simple,
        Pack.select, Pack.append, Pack.get, val, encode, UInt32.toNat_toBitVec,
        Slice.alloc_ok (n := n.eval ρ) bound, Bind.bind, Except.bind]
      erw [index_exact t (n.eval ρ), UInt32.ofNat_toNat]
      exact next (fun i => there (there (σ i))) here _ (fun i => keep i) rfl
    · cases ok
  | alloc =>
    simp only [eval] at ok
    split at ok
    · rename_i grant
      cases ok
      simp only [grant] at next
      simp only [lower, SSA.Block.letE, SSA.Block.eval, granted, World.ofHandler,
        Pure.pure, Except.pure, Arith.index, SSA.Op.simple,
        Pack.select, Pack.append, Pack.get, Cell.alloc_ok, Bind.bind, Except.bind]
      erw [show (1 : BitVec t.bits).toNat = 1 by cases t <;> decide]
      exact next (fun i => there (there i)) here _ (fun i => rfl) rfl
    · cases ok
  | dot4 args =>
    rw [eval, Prod.mk.injEq] at ok
    obtain ⟨rfl, ok⟩ := ok
    have run := dot4_ok (args.fits fit) ok
    simp only [lower, SSA.Block.letE, SSA.Block.eval, onHeap, World.ofHandler,
      Pure.pure, Except.pure, args.select env vs rep, Func.call,
      run, Bind.bind, Except.bind]
    exact next there here (.cons (encode t (a := .u32) x) vs) (fun _ => rfl) rfl
  | foreign decl l r =>
    simp only [eval] at ok
    split at ok
    · rename_i agree
      cases ok
      rw [lower]
      apply Expr.lower_correct _ _ _ _ _ _ rep
      intro Θ σ u ws keep left
      apply Expr.lower_correct _ _ _ _ _ _ (rep.rename keep)
      intro Ξ τ v zs keep' right
      simp only [SSA.Block.letE, SSA.Block.eval, World.ofHandler, Pack.select, keep' u, left, right, encode,
        Foreign.op, UInt32.ofBitVec_toBitVec, agree, Bind.bind, Except.bind]
      exact next (fun i => there (τ (σ i))) here _ (fun i => (keep' (σ i)).trans (keep i)) rfl
    · cases ok
  | check expected test =>
    rw [eval] at ok
    split at ok
    · cases ok
      rw [lower]
      exact Expr.unit.lower_correct env k ρ vs _ rep next
    · cases ok
  | intDiv rem l r =>
    rw [eval] at ok
    split at ok
    · cases ok
    rename_i nz
    split at ok
    · cases ok
    rename_i fits
    cases ok
    rw [lower]
    apply Expr.lower_correct _ _ _ _ _ _ rep
    intro Θ σ u ws keep left
    apply Expr.lower_correct _ _ _ _ _ _ (rep.rename keep)
    intro Ξ τ v zs keep' right
    simp only [SSA.Block.letE, SSA.Block.eval, Pack.select, keep' u, left, right, encode,
      IntKind.divOp_eval _ rem _ _ nz fits, Bind.bind, Except.bind]
    exact next (fun i => there (τ (σ i))) here _ (fun i => (keep' (σ i)).trans (keep i)) rfl
  | checkedRem l r | checkedDiv l r =>
    rw [eval] at ok
    split at ok
    · cases ok
    · rename_i nz
      cases ok
      have ne : (r.eval ρ).toBitVec ≠ 0 := fun eq => nz (UInt32.toBitVec_inj.mp eq)
      rw [lower]
      apply Expr.lower_correct _ _ _ _ _ _ rep
      intro Θ σ u ws keep left
      apply Expr.lower_correct _ _ _ _ _ _ (rep.rename keep)
      intro Ξ τ v zs keep' right
      simp only [SSA.Block.letE, SSA.Block.eval, Pack.select, keep' u, left, right, encode,
        Arith.remWord, Arith.remu, Arith.binary, SSA.Op.simple, Arith.Binary.apply, ite_eq_right ne, Bind.bind, Except.bind,
        pure, Except.pure]
      exact next (fun i => there (τ (σ i))) here _ (fun i => (keep' (σ i)).trans (keep i)) rfl

/-- Erase unit at the return boundary. Internally a constant i1 keeps
the source environment uniform even for a named unit binding. -/
def results : Ty → Ctx
  | .unit => []
  | a => [a.lower]

def output (t : Target) : {a : Ty} → Value a → Vals t (results a)
  | .unit, _ => .nil
  | .prod a b, x => ᵖ[encode t (a := .prod a b) x]
  | .int k, x => ᵖ[encode t (a := .int k) x]
  | .u32, x => ᵖ[encode t (a := .u32) x]
  | .bool, x => ᵖ[encode t (a := .bool) x]
  | .window m, x => ᵖ[encode t (a := .window m) x]
  | .slice, x => ᵖ[encode t (a := .slice) x]
  | .cell, x => ᵖ[encode t (a := .cell) x]

def finish : {a : Ty} → Cont t Δ a (results a)
  | .unit, _, _, _ => .ret ᵖ[]
  | .prod .., _, _, v => .ret ᵖ[v]
  | .int _, _, _, v => .ret ᵖ[v]
  | .u32, _, _, v => .ret ᵖ[v]
  | .bool, _, _, v => .ret ᵖ[v]
  | .window _, _, _, v => .ret ᵖ[v]
  | .slice, _, _, v => .ret ᵖ[v]
  | .cell, _, _, v => .ret ᵖ[v]

theorem finish_ok (vs : Vals t Δ) (h : World) (x : Value a) :
    Continues (finish (a := a)) vs h x (.ok (output t (a := a) x, h)) := by
  intro Θ σ v ws keep eq
  cases a <;> simp only [finish, SSA.Block.eval, Pack.select, eq, output]

def Program.function (code : Program Γ a) (t : Target) :
    Func t (Γ.map Ty.lower) (results a) World :=
  .single (code.lower arguments finish)

theorem Program.simulate (code : Program Γ a) (t : Target) {p : Policy} (handler : p.Handler)
    (ρ : Env Γ) (h : Heap) {x : Value a} {h' hist}
    (fit : Env.Fits t ρ) (support : code.Supported p t) (ok : code.eval handler ρ h [] = (hist, .ok (x, h'))) :
    (code.function t).eval (inputs t ρ) (World.ofHandler handler h []) =
      .ok (output t (a := a) x, World.ofHandler handler h' hist) := by
  have exec := code.lower_correct handler (exec := ()) (self := ()) trivial trivial arguments finish ρ _ h [] (inputs_rep t ρ) fit support ok
    (finish_ok _ _ _)
  simp only [function, Func.single, Func.eval, exec, Bind.bind, Except.bind]
  cases a <;> rfl

/-- The ABI precondition requires the source contract and representable input extents. -/
def requires (t : Target) (p : Policy) (P : Env Γ → Heap → Prop) : SSA.Pre t (Γ.map Ty.lower) World :=
  fun args w => ∃ (handler : p.Handler) (ρ : Env Γ) (h : Heap), P ρ h ∧ Env.Fits t ρ ∧ args = inputs t ρ ∧
    w = World.ofHandler handler h []

structure Target.MLIR.Compiled (t : Target) (src : Certified Γ a p P Q) where
  target : SSA.Verified (requires t p P) (results a)
  refines : ∀ (handler : p.Handler) (ρ : Env Γ) (h : Heap), P ρ h → Env.Fits t ρ →
    ∃ n x h' hist,
      (src.program.denote ρ).run handler n h = (hist, some (.ok (x, h'))) ∧
      Q ρ h x h' hist ∧
      target.code.eval (inputs t ρ) (World.ofHandler handler h []) =
        .ok (output t (a := a) x, World.ofHandler handler h' hist)

macro "sys_support" : tactic => `(tactic|
      first
      | exact Sys.Program.supported _ (Sys.fallible_fits _) (fun _ => Sys.fallible_accepts _)
      | exact Sys.Program.supported _ (Sys.allocFits64 _) (fun _ => Sys.unrestricted_accepts _)
      | exact Sys.Program.supported _ (Sys.library_fits _ (Sys.fallible_fits _))
          (fun _ => Sys.library_accepts _ (Sys.fallible_accepts _))
      | exact Sys.Program.supported _ (Sys.allocFits64 _)
          (fun _ => Sys.library_accepts _ (Sys.unrestricted_accepts _))
      | exact Sys.Program.supported _ (Sys.allocator_fits _)
      | exact Sys.Program.supported _ (Sys.library_fits _ (Sys.allocator_fits _))
      | exact Sys.Program.supported _ (Sys.allocFits64 _)
      | repeat' first | exact True.intro | apply And.intro)

def Target.MLIR.compile (t : Target) (src : Certified Γ a p P Q)
    (support : src.program.Supported p t := by sys_support) : Target.MLIR.Compiled t src where
  target := {
    code := src.program.function t
    safe := by
      rintro _ _ ⟨handler, ρ, h, pre, fit, rfl, rfl⟩
      obtain ⟨x, h', _, _, ok, _⟩ := src.eval_correct handler ρ h pre
      exact ⟨_, _, src.program.simulate t handler ρ h fit support ok⟩
  }
  refines := by
    intro handler ρ h pre fit
    obtain ⟨x, h', hist, n, ok, run, post⟩ := src.eval_correct handler ρ h pre
    exact ⟨n, x, h', hist, run, post, src.program.simulate t handler ρ h fit support ok⟩

end
end Sys
