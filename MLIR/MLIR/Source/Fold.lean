module

/-! A source fragment with no SSA or target-specific concepts. One iteration
can inspect the accumulator and current element of an immutable slice. -/
namespace MLIR.Source
@[expose] public section

abbrev U32 := BitVec 32

inductive Binary where
  | add | sub | mul | div

def Binary.eval (op : Binary) (x y : U32) : Option U32 :=
  match op with
  | .add => some (x + y)
  | .sub => some (x - y)
  | .mul => some (x * y)
  | .div => if y = 0 then none else some (x / y)

inductive Expr where
  | acc | item
  | lit (n : U32)
  | binary (op : Binary) (left right : Expr)
  | ifZero (test yes no : Expr)

instance : Add Expr := ⟨.binary .add⟩
instance : Sub Expr := ⟨.binary .sub⟩
instance : Mul Expr := ⟨.binary .mul⟩
instance : Div Expr := ⟨.binary .div⟩
instance (n : Nat) [NeZero (2^32 - n)] : OfNat Expr n := ⟨.lit (BitVec.ofNat 32 n)⟩

-- Normalize only source operators. Unfolding the generic arithmetic typeclasses
-- also changes the bit-vector operations in the programmer's invariant.
theorem Expr.add_eq (x y : Expr) : x + y = .binary .add x y := rfl
theorem Expr.sub_eq (x y : Expr) : x - y = .binary .sub x y := rfl
theorem Expr.mul_eq (x y : Expr) : x * y = .binary .mul x y := rfl
theorem Expr.div_eq (x y : Expr) : x / y = .binary .div x y := rfl
theorem Expr.num_eq (n : Nat) [NeZero (2^32 - n)] :
    (OfNat.ofNat n : Expr) = .lit (BitVec.ofNat 32 n) := rfl

def Expr.eval (a x : U32) : Expr → Option U32
  | .acc => some a
  | .item => some x
  | .lit n => some n
  | .binary op l r => do op.eval (← l.eval a x) (← r.eval a x)
  | .ifZero c yes no => do
    if (← c.eval a x) = 0 then yes.eval a x else no.eval a x

structure Program where
  init : U32
  body : Expr

def Program.fold (init : U32) (body : Expr → Expr → Expr) : Program :=
  ⟨init, body .acc .item⟩

def Expr.run (body : Expr) : List U32 → U32 → Option U32
  | [], a => some a
  | x :: xs, a => do body.run xs (← body.eval a x)

def Program.eval (p : Program) (xs : List U32) := p.body.run xs p.init

abbrev Pre := List U32 → Prop
abbrev Post := List U32 → U32 → Prop

def Correct (p : Program) (P : Pre) (Q : Post) : Prop :=
  ∀ xs, P xs → ∃ y, p.eval xs = some y ∧ Q xs y

/-- The only partial scalar operation is unsigned division. -/
def Binary.wp (op : Binary) (x y : U32) (Q : U32 → Prop) : Prop :=
  match op with
  | .add => Q (x + y)
  | .sub => Q (x - y)
  | .mul => Q (x * y)
  | .div => y ≠ 0 ∧ Q (x / y)

def Expr.wp (a x : U32) : Expr → (U32 → Prop) → Prop
  | .acc, Q => Q a
  | .item, Q => Q x
  | .lit n, Q => Q n
  | .binary op l r, Q => l.wp a x fun u => r.wp a x fun v => op.wp u v Q
  | .ifZero c yes no, Q => c.wp a x fun v =>
    (v = 0 → yes.wp a x Q) ∧ (v ≠ 0 → no.wp a x Q)

theorem Expr.wp_sound (e : Expr) (a x : U32) (Q : U32 → Prop) (vc : e.wp a x Q) :
    ∃ y, e.eval a x = some y ∧ Q y := by
  induction e generalizing Q with
  | acc | item | lit => exact ⟨_, rfl, vc⟩
  | binary op l r il ir =>
    obtain ⟨u, hl, h⟩ := il _ vc
    obtain ⟨v, hr, h⟩ := ir _ h
    simp only [eval, hl, hr, bind, Option.bind]
    cases op with
    | add | sub | mul => exact ⟨_, rfl, h⟩
    | div => exact ⟨_, by simp only [Binary.eval, ite_eq_right h.1], h.2⟩
  | ifZero c yes no ic iy ino =>
    obtain ⟨v, hc, h⟩ := ic _ vc
    simp only [eval, hc, bind, Option.bind]
    split
    · exact iy _ (h.1 ‹_›)
    · exact ino _ (h.2 ‹_›)

/-- The invariant sees the consumed prefix, unconsumed suffix and current
accumulator. Each step removes one element from the suffix. -/
abbrev Invariant := List U32 → List U32 → U32 → Prop

structure Obligations (p : Program) (P : Pre) (Q : Post) (inv : Invariant) : Prop where
  init : ∀ xs, P xs → inv [] xs p.init
  step : ∀ done x rest a, inv done (x :: rest) a →
    p.body.wp a x (inv (done ++ [x]) rest)
  exit : ∀ done a, inv done [] a → Q done a

theorem Obligations.sound (vc : Obligations p P Q inv) : Correct p P Q := by
  have loop : ∀ rest done a, inv done rest a →
      ∃ y, p.body.run rest a = some y ∧ Q (done ++ rest) y := by
    intro rest
    induction rest with
    | nil =>
      intro done a h
      exact ⟨a, rfl, by simpa using vc.exit done a h⟩
    | cons x rest ih =>
      intro done a h
      obtain ⟨b, step, next⟩ := Expr.wp_sound _ _ _ _ (vc.step done x rest a h)
      obtain ⟨y, run, post⟩ := ih _ _ next
      exact ⟨y, by simp [Expr.run, step, run], by simpa using post⟩
  intro xs h
  exact loop xs [] _ (vc.init xs h)

macro "source_wp" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) [Expr.wp, Binary.wp,
    Expr.add_eq, Expr.sub_eq, Expr.mul_eq, Expr.div_eq, Expr.num_eq])

/-- Generate initialization, preservation and exit goals in the source
language. The default invariant suffices for many element-wise safety proofs. -/
macro "fold_vc " inv:term : tactic => `(tactic|
  (apply Obligations.sound (inv := $inv)
   constructor <;> intros <;>
     simp (config := {failIfUnchanged := false}) only [Program.fold] <;> source_wp))

macro "fold_safety" : tactic => `(tactic| fold_vc (fun _ _ _ => True))

structure Certified (P : Pre) (Q : Post) where
  program : Program
  correct : Correct program P Q

end
end MLIR.Source
