module

public import Sys.Foreign
public import Sys.Integer
public import MetaCompilation.Runtime.Quad
public import MetaCompilation.Runtime.Atomic

/-! The closed runtime vocabulary of the systems eDSL. Only the interpreter
uses Lean functions as continuations. A source binder extends a typed context. -/
open MetaCompilation.Runtime

namespace Sys
@[expose] public section

/-- A handle to one word. Liveness, size and initialization are checked on access. -/
structure Cell where
  base : Ref

/-- A contiguous allocation of 32-bit words. Size is in elements.
A successful access checks that the descriptor matches the live allocation. -/
structure Slice where
  base : Ref
  size : UInt32

def Cell.slice (p : Cell) : Slice := ⟨p.base, 1⟩

def Slice.index (i : UInt32) : Index := BitVec.ofNat 64 i.toNat

def Slice.length (s : Slice) : Exec UInt32 := fun h => do
  let _ ← Heap.lookup h s.base s.size
  return (s.size, h)

def Slice.load (s : Slice) (i : UInt32) := Heap.load s.size s.base (index i)
def Slice.store (s : Slice) (i x : UInt32) := Heap.store s.size s.base (index i) x.toBitVec

@[simp] theorem Cell.slice_size (p : Cell) : p.slice.size = 1 := rfl
@[simp] theorem Cell.slice_base (p : Cell) : p.slice.base = p.base := rfl

@[simp] theorem Cell.load_zero (p : Cell) : p.slice.load 0 = Heap.load 1 p.base 0 := rfl

@[simp] theorem Cell.store_zero (p : Cell) (x : UInt32) :
    p.slice.store 0 x = Heap.store 1 p.base 0 x.toBitVec := rfl

def Cell.read (p : Cell) : Sys UInt32 := do
  let x ← atomic (Heap.load 1 p.base 0)
  pure (UInt32.ofBitVec x)

def Cell.write (p : Cell) (x : UInt32) : Sys Unit :=
  atomic (Heap.store 1 p.base 0 x.toBitVec)

def Cell.alloc : Sys Cell := do
  if ← ask (.allocate 1) then
    return ⟨← atomic (Heap.alloc 1)⟩
  else
    atomic fun _ => .error .allocationFailed

def Slice.alloc (n : UInt32) : Sys Slice := do
  if ← ask (.allocate n) then
    return ⟨← atomic (Heap.alloc n), n⟩
  else
    atomic fun _ => .error .allocationFailed

def Slice.release (s : Slice) : Sys Unit := atomic (Heap.dealloc s.size s.base)

def Cell.free (p : Cell) : Sys Unit := atomic (Heap.dealloc 1 p.base)

/-- Source assertions are obligations for every permitted execution.
The compiler can erase them once it has the safety certificate. -/
def check (expected test : Bool) : Sys Unit :=
  if test = expected then pure () else atomic fun _ => .error .assertionFailed

def checkedRem (x y : UInt32) : Sys UInt32 :=
  if y = 0 then atomic fun _ => .error .divisionByZero else pure (x % y)

def checkedDiv (x y : UInt32) : Sys UInt32 :=
  if y = 0 then atomic fun _ => .error .divisionByZero else pure (x / y)

def checkedIntDiv (k : IntKind) (rem : Bool) (x y : BitVec k.bits) : Sys (BitVec k.bits) :=
  if y = 0 then atomic fun _ => .error .divisionByZero
  else if k.divOverflow x y then atomic fun _ => .error .poison
  else pure (k.divResult rem x y)

/-- A contiguous borrow of a live slice. The static proof excludes a
wrapped end offset, even for windows supplied by a caller. -/
structure Window where
  source : Slice
  start : Nat
  count : UInt32
  within : start + count.toNat ≤ source.size.toNat

def Slice.full (s : Slice) : Window := ⟨s, 0, s.size, by simp⟩

namespace Window

def cut (w : Window) (i n : UInt32) (bound : i.toNat + n.toNat ≤ w.count.toNat) : Window :=
  ⟨w.source, w.start + i.toNat, n, by have := w.within; omega⟩

def sub (w : Window) (i n : UInt32) : Exec Window := fun h => do
  let _ ← Heap.lookup h w.source.base w.source.size
  if bound : i.toNat + n.toNat ≤ w.count.toNat then
    return (w.cut i n bound, h)
  else .error .outOfBounds

def width (w : Window) : Exec UInt32 := fun h => do
  let _ ← Heap.lookup h w.source.base w.source.size
  return (w.count, h)

def load (w : Window) (i : UInt32) : Exec Word := fun h =>
  if i.toNat < w.count.toNat then
    Heap.load w.source.size w.source.base (BitVec.ofNat 64 (w.start + i.toNat)) h
  else .error .outOfBounds

def store (w : Window) (i x : UInt32) : Exec Unit := fun h =>
  if i.toNat < w.count.toNat then
    Heap.store w.source.size w.source.base (BitVec.ofNat 64 (w.start + i.toNat)) x.toBitVec h
  else .error .outOfBounds

end Window

inductive Ty where
  | int (kind : IntKind)
  | u32 | cell | unit | bool | slice | window (writable : Bool)
  | prod (left right : Ty)

abbrev Value : Ty → Type
  | .int k => BitVec k.bits
  | .u32 => UInt32
  | .cell => Cell
  | .unit => Unit
  | .bool => Bool
  | .slice => Slice
  | .window _ => Window
  | .prod a b => Value a × Value b

abbrev Env (Γ : List Ty) := ∀ {t}, Var Γ t → Value t

def Env.empty : Env [] := fun v => nomatch v

def Env.push (ρ : Env Γ) (x : Value t) : Env (t :: Γ)
  | _, .here => x
  | _, .there v => ρ v

/-- Both arguments are pure and total, including for conjunction and disjunction. -/
inductive BoolOp where
  | and | or | xor | eq
  deriving DecidableEq

@[simp] def BoolOp.eval (op : BoolOp) (x y : Bool) : Bool :=
  match op with
  | .and => x && y
  | .or => x || y
  | .xor => x ^^ y
  | .eq => x == y

inductive Expr (Γ : List Ty) : Ty → Type where
  | var (v : Var Γ t) : Expr Γ t
  | integer (k : IntKind) (x : BitVec k.bits) : Expr Γ (.int k)
  | logic (op : BoolOp) (x y : Expr Γ .bool) : Expr Γ .bool
  | negate (x : Expr Γ .bool) : Expr Γ .bool
  | intOp (op : IntOp) (x y : Expr Γ (.int k)) : Expr Γ (.int k)
  | intShift (left : Bool) (x y : Expr Γ (.int k)) : Expr Γ (.int k)
  | intCmp (equal : Bool) (x y : Expr Γ (.int k)) : Expr Γ .bool
  | intCast (dest : IntKind) (x : Expr Γ (.int k)) : Expr Γ (.int dest)
  | fromWord (dest : IntKind) (x : Expr Γ .u32) : Expr Γ (.int dest)
  | toWord (x : Expr Γ (.int k)) : Expr Γ .u32
  | const (x : UInt32) : Expr Γ .u32
  | unit : Expr Γ .unit
  | bool (b : Bool) : Expr Γ .bool
  | pair (x : Expr Γ a) (y : Expr Γ b) : Expr Γ (.prod a b)
  | fst (p : Expr Γ (.prod a b)) : Expr Γ a
  | snd (p : Expr Γ (.prod a b)) : Expr Γ b
  | singleton (c : Expr Γ .cell) : Expr Γ .slice
  | shl (x y : Expr Γ .u32) : Expr Γ .u32
  | shr (x y : Expr Γ .u32) : Expr Γ .u32
  | band (x y : Expr Γ .u32) : Expr Γ .u32
  | bor (x y : Expr Γ .u32) : Expr Γ .u32
  | bxor (x y : Expr Γ .u32) : Expr Γ .u32
  | sub (x y : Expr Γ .u32) : Expr Γ .u32
  | eq (x y : Expr Γ .u32) : Expr Γ .bool
  | lt (x y : Expr Γ .u32) : Expr Γ .bool
  | add (x y : Expr Γ .u32) : Expr Γ .u32
  | mul (x y : Expr Γ .u32) : Expr Γ .u32

def Expr.eval (ρ : Env Γ) : Expr Γ t → Value t
  | .var v => ρ v
  | .integer _ x => x
  | .logic op x y => op.eval (x.eval ρ) (y.eval ρ)
  | .negate x => !(x.eval ρ)
  | .intOp op x y => op.eval (x.eval ρ) (y.eval ρ)
  | .intShift (k := k) left x y => k.shift left (x.eval ρ) (y.eval ρ)
  | .intCmp (k := k) equal x y => k.compare equal (x.eval ρ) (y.eval ρ)
  | .intCast (k := k) dest x => k.resize dest.bits (x.eval ρ)
  | .fromWord dest x => (x.eval ρ).toBitVec.setWidth dest.bits
  | .toWord (k := k) x => UInt32.ofBitVec (k.resize 32 (x.eval ρ))
  | .const x => x
  | .unit => ()
  | .bool b => b
  | .pair x y => (x.eval ρ, y.eval ρ)
  | .fst p => (p.eval ρ).1
  | .snd p => (p.eval ρ).2
  | .singleton c => (c.eval ρ).slice
  | .shl x y => x.eval ρ <<< y.eval ρ
  | .shr x y => x.eval ρ >>> y.eval ρ
  | .band x y => x.eval ρ &&& y.eval ρ
  | .bor x y => x.eval ρ ||| y.eval ρ
  | .bxor x y => x.eval ρ ^^^ y.eval ρ
  | .sub x y => x.eval ρ - y.eval ρ
  | .eq x y => decide (x.eval ρ = y.eval ρ)
  | .lt x y => decide (x.eval ρ < y.eval ρ)
  | .add x y => x.eval ρ + y.eval ρ
  | .mul x y => x.eval ρ * y.eval ρ

/-- Arguments are named source values in signature order. A let binding
can compute an argument once before the call. -/
inductive Args (Γ : List Ty) : List Ty → Type where
  | nil : Args Γ []
  | cons (v : Var Γ a) (rest : Args Γ Δ) : Args Γ (a :: Δ)

def Args.eval (ρ : Env Γ) : Args Γ Δ → Env Δ
  | .nil => Env.empty
  | .cons v rest => Env.push (rest.eval ρ) (ρ v)

def Env.iter (ρ : Env Γ) (i : Nat) (x : Value a) : Env (.u32 :: a :: Γ) :=
  Env.push (Env.push ρ x) (UInt32.ofNat i)

/-- A finite fold with an unsigned iteration count. Indices are exposed
to the body as words. The iteration count itself is a natural number. -/
def foldFrom (body : Nat → α → Sys α) : Nat → Nat → α → Sys α
  | 0, _, x => pure x
  | n + 1, i, x => do
    let y ← body i x
    foldFrom body n (i + 1) y

def Slice.rmw (kind : Atomic) (s : Slice) (i arg : UInt32) : Exec UInt32 := fun h => do
  let (old, mid) ← s.load i h
  let (_, after) ← s.store i (.ofBitVec (kind.update old arg.toBitVec)) mid
  return (.ofBitVec old, after)

abbrev DotArgs : List Ty := [.slice, .u32, .slice, .u32]

def dot4 (ρ : Env DotArgs) : Exec UInt32 := fun h => do
  let a := ρ .here
  let b := ρ (.there (.there .here))
  let x ← Quad.load a.size a.base (ρ (.there .here)).toNat h
  let y ← Quad.load b.size b.base (ρ (.there (.there (.there .here)))).toNat h
  return ((x.mul y).sum, h)

/-- A recursive body has exactly one typed function in scope. Ordinary
programs are closed. The parameter is independent of the local variables. -/
abbrev RecScope := Option (List Ty × Ty)

abbrev RecSlot (F : List Ty → Ty → Type) : RecScope → Type
  | none => Unit
  | some (args, result) => F args result

def RecRel {F G : List Ty → Ty → Type} (R : ∀ Γ a, F Γ a → G Γ a → Prop) :
    {δ : RecScope} → RecSlot F δ → RecSlot G δ → Prop
  | none, _, _ => True
  | some (Γ, a), x, y => R Γ a x y

/-- The budget counts live frames, including the entry frame. Sibling
calls each receive the same remaining depth. -/
def descend (empty : α → β) (step : (α → β) → α → β) : Nat → α → β
  | 0, x => empty x
  | n + 1, x => step (descend empty step n) x

abbrev RecMeaning := RecSlot (fun Γ a => Env Γ → Sys (Value a))

def recursiveMeaning (step : (Env Γ → Sys (Value a)) → Env Γ → Sys (Value a)) :=
  descend (fun _ => atomic fun _ => .error .assertionFailed) step

inductive Program : List Ty → Ty → (scope : RecScope := none) → Type where
  | ret (x : Expr Γ t) : Program Γ t δ
  | bind (action : Program Γ a δ) (next : Program (a :: Γ) b δ) : Program Γ b δ
  | call (callee : Program Δ a) (args : Args Γ Δ) : Program Γ a δ
  | selfCall (args : Args Γ Δ) : Program Γ a (some (Δ, a))
  | recursive (depth : Nat) (body : Program Δ a (some (Δ, a))) (args : Args Γ Δ) : Program Γ a δ
  | fold (count : Expr Γ .u32) (init : Expr Γ a)
      (body : Program (.u32 :: a :: Γ) a δ) : Program Γ a δ
  | switch (tag : Expr Γ .u32) (left right : Program Γ a δ) : Program Γ a δ
  | branch (test : Expr Γ .bool) (yes no : Program Γ a δ) : Program Γ a δ
  | length (s : Expr Γ .slice) : Program Γ .u32 δ
  | get (s : Expr Γ .slice) (i : Expr Γ .u32) : Program Γ .u32 δ
  | set (s : Expr Γ .slice) (i x : Expr Γ .u32) : Program Γ .unit δ
  | borrow (writable : Bool) (s : Expr Γ .slice) (i n : Expr Γ .u32) : Program Γ (.window writable) δ
  | reborrow (shared : Bool) (w : Expr Γ (.window m)) (i n : Expr Γ .u32) :
      Program Γ (.window (if shared then false else m)) δ
  | width (w : Expr Γ (.window m)) : Program Γ .u32 δ
  | peek (w : Expr Γ (.window m)) (i : Expr Γ .u32) : Program Γ .u32 δ
  | poke (w : Expr Γ (.window true)) (i x : Expr Γ .u32) : Program Γ .unit δ
  | alloc : Program Γ .cell δ
  | allocSlice (n : Expr Γ .u32) : Program Γ .slice δ
  /-- Only the success arm obtains a handle to the new allocation. -/
  | attempt (n : Expr Γ .u32) (yes : Program (.slice :: Γ) a δ) (no : Program Γ a δ) : Program Γ a δ
  | release (s : Expr Γ .slice) : Program Γ .unit δ
  | rmw (kind : Atomic) (s : Expr Γ .slice) (i arg : Expr Γ .u32) : Program Γ .u32 δ
  | dot4 (args : Args Γ DotArgs) : Program Γ .u32 δ
  | foreign (decl : Foreign) (x y : Expr Γ .u32) : Program Γ .u32 δ
  | check (expected : Bool) (test : Expr Γ .bool) : Program Γ .unit δ
  | intDiv (rem : Bool) (x y : Expr Γ (.int k)) : Program Γ (.int k) δ
  | checkedRem (x y : Expr Γ .u32) : Program Γ .u32 δ
  | checkedDiv (x y : Expr Γ .u32) : Program Γ .u32 δ

def Program.free (c : Expr Γ .cell) : Program Γ .unit δ := .release (.singleton c)

def Program.read (c : Expr Γ .cell) : Program Γ .u32 δ := .get (.singleton c) (.const 0)

def Program.write (c : Expr Γ .cell) (x : Expr Γ .u32) : Program Γ .unit δ :=
  .set (.singleton c) (.const 0) x

def Program.denote (ρ : Env Γ) (code : Program Γ t δ) (self : RecMeaning δ := by exact ()) :
    Sys (Value t) :=
  match code with
  | .ret x => pure (x.eval ρ)
  | .bind action next => do
    let x ← action.denote ρ self
    next.denote (Env.push ρ x) self
  | .call callee args => callee.denote (args.eval ρ)
  | .selfCall args => self (args.eval ρ)
  | .recursive depth body args =>
    recursiveMeaning (fun recCall env => body.denote env recCall) depth (args.eval ρ)
  | .fold count init body =>
    foldFrom (fun i x => body.denote (Env.iter ρ i x) self) (count.eval ρ).toNat 0 (init.eval ρ)
  | .switch tag left right =>
    if tag.eval ρ = 0 then left.denote ρ self else
    if tag.eval ρ = 1 then right.denote ρ self else atomic fun _ => .error .invalidTag
  | .branch test yes no => if test.eval ρ then yes.denote ρ self else no.denote ρ self
  | .length s => atomic (s.eval ρ).length
  | .get s i => do
    let x ← atomic ((s.eval ρ).load (i.eval ρ))
    pure (UInt32.ofBitVec x)
  | .set s i x => atomic ((s.eval ρ).store (i.eval ρ) (x.eval ρ))
  | .borrow _ s i n => atomic ((s.eval ρ).full.sub (i.eval ρ) (n.eval ρ))
  | .reborrow _ w i n => atomic ((w.eval ρ).sub (i.eval ρ) (n.eval ρ))
  | .width w => atomic (w.eval ρ).width
  | .peek w i => do
    let x ← atomic ((w.eval ρ).load (i.eval ρ))
    pure (UInt32.ofBitVec x)
  | .poke w i x => atomic ((w.eval ρ).store (i.eval ρ) (x.eval ρ))
  | .alloc => Cell.alloc
  | .allocSlice n => Slice.alloc (n.eval ρ)
  | .attempt n yes no => do
    let count := n.eval ρ
    if ← ask (.allocate count) then
      let base ← atomic (Heap.alloc count)
      yes.denote (Env.push (t := .slice) ρ ⟨base, count⟩) self
    else no.denote ρ self
  | .release s => (s.eval ρ).release
  | .rmw kind s i x => atomic ((s.eval ρ).rmw kind (i.eval ρ) (x.eval ρ))
  | .dot4 args => atomic (Sys.dot4 (args.eval ρ))
  | .foreign decl x y => decl.invoke (x.eval ρ) (y.eval ρ)
  | .check expected test => Sys.check expected (test.eval ρ)
  | .intDiv (k := k) rem x y => checkedIntDiv k rem (x.eval ρ) (y.eval ρ)
  | .checkedRem x y => Sys.checkedRem (x.eval ρ) (y.eval ρ)
  | .checkedDiv x y => Sys.checkedDiv (x.eval ρ) (y.eval ρ)

end
end Sys
