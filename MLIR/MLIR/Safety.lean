module

public import MLIR.SmallStep

open MetaCompilation.Runtime

namespace MLIR
@[expose] public section

abbrev Pre (Γ : Context) := Inputs Γ → Heap → Prop
abbrev Post := Word → Heap → Prop

/-- This fragment terminates. A fault never satisfies a postcondition. -/
def wp (p : Block Γ) (Q : Post) (ρ : Inputs Γ) (h : Heap) : Prop :=
  match p.eval ρ h with
  | .error _ => False
  | .ok (x, h') => Q x h'

def Triple (P : Pre Γ) (p : Block Γ) (Q : Post) : Prop :=
  ∀ ρ h, P ρ h → wp p Q ρ h

/-- No finite execution from an allowed initial state may fault. -/
def Safe (P : Pre Γ) (p : Block Γ) : Prop :=
  ∀ ρ h, P ρ h → Frame.machine.Safe (.start p ρ h)

theorem safe_iff (P : Pre Γ) (p : Block Γ) :
    Safe P p ↔ ∀ ρ h, P ρ h → ∃ x h', p.eval ρ h = .ok (x, h') := by
  simp only [Safe, Frame.safe_iff_eval]

theorem wp_iff_totalCorrect (p : Block Γ) (Q : Post) (ρ : Inputs Γ) (h : Heap) :
    wp p Q ρ h ↔ Frame.machine.TotalCorrect (.start p ρ h) Q := by
  unfold wp
  simp only [Machine.TotalCorrect, Machine.PartialCorrect, Machine.Terminates,
    Frame.safe_iff_eval, Frame.finishes_iff_eval]
  cases p.eval ρ h with
  | error => simp
  | ok v => cases v; simp

/-- The Phase 0 weakest precondition still discharges safety on finite blocks. -/
theorem safe_iff_triple (P : Pre Γ) (p : Block Γ) :
    Safe P p ↔ Triple P p (fun _ _ => True) := by
  rw [safe_iff]
  unfold Triple wp
  apply forall_congr'; intro ρ
  apply forall_congr'; intro h
  apply imp_congr_right; intro _
  cases p.eval ρ h with
  | error => simp
  | ok v => cases v; simp

theorem Triple.safe {P : Pre Γ} {p : Block Γ} {Q : Post} (proof : Triple P p Q) :
    Safe P p := by
  rw [safe_iff_triple]
  intro ρ h hP
  have hs : wp p Q ρ h := proof ρ h hP
  unfold wp at *
  cases he : p.eval ρ h with
  | error e => rw [he] at hs; exact hs
  | ok => trivial

/-- Every caller must establish P. Proofs and contracts erase at runtime. -/
structure Verified (P : Pre Γ) where
  code : Block Γ
  safe : Safe P code

/-- A write or deallocation at one allocation leaves all other lookups intact. -/
theorem Heap.lookup_other (h : Heap) (a b : Ref) (n : UInt32) (v : Option Buffer)
    (disjoint : a.id ≠ b.id) :
    Heap.lookup (h.setIfInBounds a.id v) b n = Heap.lookup h b n := by
  simp [Heap.lookup, disjoint]

/-- Symbolically execute the supported operations using known heap and argument facts.
Unsolved obligations remain ordinary Lean goals. -/
macro "mlir_safety" : tactic => `(tactic|
  (try rw [safe_iff_triple]
   intro ρ h hP
   repeat obtain ⟨_, hP⟩ := hP
   simp only [wp, Block.eval, Block.evalWith, Op.evalWith, Heap.model, Env.push, Heap.load, Heap.store, Heap.dealloc,
     Heap.alloc, bind, Except.bind, pure, Except.pure] <;>
   simp_all (config := {failIfUnchanged := false}) [Heap.lookup_other]))

end
end MLIR
