module
public import Sys.Loan

/-! A site number counts memory events along one execution path. A path
of loan IDs names the current window followed by its ancestors. A use
through a child therefore keeps the parent alive too. -/
open MetaCompilation.Runtime

namespace Sys.Loan
@[expose] public section

abbrev Path := List Nat

inductive Effect where
  | lend (claim : Claim)
  | access (claim : Claim)
  | release (base : Ref)
  | touch
  deriving Repr, DecidableEq

structure Event where
  via : Path
  effect : Effect
  deriving Repr, DecidableEq

def Effect.Allowed (loan : Claim) : Effect → Prop
  | .lend other | .access other => loan.Compatible other
  | .release r => loan.base ≠ r
  | .touch => True

instance (loan : Claim) (e : Effect) : Decidable (e.Allowed loan) := by
  cases e <;> unfold Effect.Allowed <;> infer_instance

/-- An operation through a loan or its descendants uses its permission.
Every other operation must respect the suspended permission. -/
def Event.Allowed (id : Nat) (loan : Claim) (e : Event) : Prop :=
  id ∈ e.via ∨ e.effect.Allowed loan

instance (id : Nat) (loan : Claim) (e : Event) : Decidable (e.Allowed id loan) := by
  unfold Event.Allowed
  infer_instance

/-- Number of events from the start of the suffix through the last use.
The lifetime is empty when the binding is unused. -/
def extent (id : Nat) : List Event → Nat
  | [] => 0
  | e :: es =>
    let rest := extent id es
    if rest = 0 ∧ id ∉ e.via then 0 else rest + 1

theorem extent_le (id : Nat) (es : List Event) : extent id es ≤ es.length := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    rw [extent, List.length_cons]
    split <;> omega

variable {id : Nat} {loan access : Claim}

theorem extent_zero : extent id es = 0 ↔ ∀ e ∈ es, id ∉ e.via := by
  induction es with
  | nil => simp [extent]
  | cons e es ih => simp [extent, ih]; grind

theorem last_use (id : Nat) (es : List Event) :
    ∀ e ∈ es.drop (extent id es), id ∉ e.via := by
  induction es with
  | nil => simp
  | cons e es ih =>
    by_cases ended : extent id (e :: es) = 0
    · rw [ended, List.drop_zero]
      exact extent_zero.mp ended
    · rw [extent] at ended ⊢
      split
      · rename_i test; simp [test] at ended
      · exact ih

theorem minimal (id : Nat) (es : List Event) (n : Nat)
    (ended : ∀ e ∈ es.drop n, id ∉ e.via) : extent id es ≤ n := by
  induction es generalizing n with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    cases n with
    | zero => exact Nat.le_of_eq (extent_zero.mpr (by simpa using ended))
    | succ n =>
      have lt := ih n ended
      rw [extent]; split <;> omega

/-- A residual source goal identifies both the opening and the conflicting
operation. These indices refer to the selected branch and loop iterations. -/
structure At (opening site : Nat) (loan : Claim) (op : Event) : Prop where
  later : opening < site
  allowed : op.Allowed opening loan

theorem at_iff : At opening site loan op ↔ opening < site ∧ op.Allowed opening loan :=
  ⟨fun ok => ⟨ok.later, ok.allowed⟩, fun ok => ⟨ok.1, ok.2⟩⟩

def Guard (opening site : Nat) (loan : Claim) : List Event → Prop
  | [] => True
  | e :: rest => At opening site loan e ∧ Guard opening (site + 1) loan rest

def ValidFrom (site : Nat) : List Event → Prop
  | [] => True
  | e :: rest =>
    (match e.effect with
    | .lend claim => Guard site (site + 1) claim (rest.take (extent site rest))
    | _ => True) ∧ ValidFrom (site + 1) rest

theorem Guard.allowed (ok : Guard opening site loan es) (mem : e ∈ es) :
    e.Allowed opening loan := by
  induction es generalizing site with
  | nil => contradiction
  | cons op es ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ok.1.2
    · exact ih ok.2 tail

theorem ValidFrom.suffix (before rest : List Event) (ok : ValidFrom pos (before ++ rest)) :
    ValidFrom (pos + before.length) rest := by
  induction before generalizing pos with
  | nil => exact ok
  | cons a before ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih ok.2

theorem protected_at (ok : ValidFrom id (⟨via, .lend loan⟩ :: rest))
    (op : Event) (during : op ∈ rest.take (extent id rest)) (external : id ∉ op.via) :
    op.effect.Allowed loan :=
  (Guard.allowed ok.1 during).resolve_left external

theorem cannot_release (ok : ValidFrom id (⟨via, .lend loan⟩ :: rest))
    (during : (⟨[], .release loan.base⟩ : Event) ∈ rest.take (extent id rest)) : False :=
  protected_at ok _ during (by simp) rfl

theorem no_conflict (ok : ValidFrom id (⟨via, .lend loan⟩ :: rest))
    (during : (⟨origin, .access access⟩ : Event) ∈ rest.take (extent id rest))
    (external : id ∉ origin) : loan.perm.Compatible access.perm :=
  Claim.compatible_iff.mp (protected_at ok _ during external)

end
end Sys.Loan
