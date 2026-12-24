module

public import MLIR.Sys.Automation
public import Std.WP
public import Std.Tactic.Do

/-! Lean's verification condition generator can work directly on the denotation
of a typed program. Its precondition is exactly the existing all-prefix triple.
Faults remain invalid and cannot be accepted via an exception postcondition. -/
namespace MLIR.Sys
open Std.WP Lean.Order
@[expose] public section

/-- Every state includes the policy and the complete history of replies. -/
abbrev Assertions := Policy → Heap → History → Prop

instance sysWP {α : Type} : WP (Sys α) α Assertions EStack⟨⟩ where
  trans x := ⟨fun Q _ p h hist => x.Triple p h hist (fun a h' hist' => Q a p h' hist')⟩
  trans_monotone _ := fun _ _ _ _ _ imp p _ _ ok =>
    MLIR.Sys.Triple.mono ok (fun a h' hist' => imp a p h' hist')

instance : WPMonad Sys Assertions EStack⟨⟩ where
  toWP _ := inferInstance
  pure_le_wp_pure _ _ _ := fun _ _ _ ok => triple_pure ok
  bind_le_wp_bind _ _ _ _ := fun _ _ _ ok => MLIR.Sys.Triple.bind ok

@[spec] theorem atomic_spec (f : Exec α) (Q : α → Assertions) :
    ⦃fun p h hist => ∃ a h', f h = .ok (a, h') ∧ Q a p h' hist⦄ atomic f ⦃Q⦄ := by
  constructor
  rintro p h hist ⟨a, h', ok, next⟩
  exact triple_atomic ok next

@[spec] theorem ask_spec (q : Request) (Q : q.Reply → Assertions) :
    ⦃fun p h hist => ∀ r, p.permits hist q r → Q r p h (⟨q, r⟩ :: hist)⦄ ask q ⦃Q⦄ := by
  constructor
  intro p h hist ok
  exact triple_ask ok

@[spec] theorem checkedDiv_spec (x y : UInt32) (Q : UInt32 → Assertions) :
    ⦃fun p h hist => y ≠ 0 ∧ Q (x / y) p h hist⦄ checkedDiv x y ⦃Q⦄ := by
  constructor
  intro p h hist ok
  rw [checkedDiv, ite_eq_right ok.1]
  exact triple_pure ok.2

@[spec] theorem foldFrom_spec (body : Nat → α → Sys α) (n : Nat) (x : α) (Q : α → Assertions) :
    ⦃fun p h hist => ∃ inv, LoopVC body p n x h hist (fun a => Q a p) inv⦄
      foldFrom body n 0 x ⦃Q⦄ := by
  constructor
  rintro p h hist ⟨inv, vc⟩
  exact vc.sound

/-- Start verification in the concrete state of the source contract. -/
inductive AtState (p : Policy) (h : Heap) (hist : History) : Assertions where
  | refl : AtState p h hist p h hist

theorem of_vcgen {x : Sys α} {p : Policy} {h : Heap} {hist : History} {Q : Post α}
    (proof : ⦃AtState p h hist⦄ x
      ⦃fun a _ => Q a⦄) : x.Triple p h hist Q :=
  proof.le_wp p h hist .refl

/-- Generate goals from the source semantics. The generator only sees
the denotation of the closed syntax already accepted by Sys. -/
macro "sys_vcgen" : tactic => `(tactic|
  (apply of_vcgen
   simp (config := {failIfUnchanged := false}) only [Program.denote, Expr.eval, Env.iter, Env.push]
   open scoped Std.WP Lean.Order in
     set_option experimental.vcgen true in
       vcgen
   all_goals try cases ‹AtState _ _ _ _ _ _›
   all_goals simp (config := {failIfUnchanged := false})))

/-- Resume VC generation after resolving a length or load with the
provided list model. Other obligations stay available to the caller. -/
macro "sys_vcgen" " using " rep:term : tactic => `(tactic|
  (sys_vcgen
   all_goals try (sys_slice $rep <;> try sys_vcgen)))

/-- Read-only left folds preserve the heap and history. The programmer
supplies the mathematical prefix function, which determines the invariant. -/
theorem scan_rule {s : Slice} {h : Heap} {xs : List UInt32}
    (rep : s.Models h xs) (scan : List UInt32 → α)
    {body : Nat → α → Sys α} {p : Policy} {x : α} {hist : History} {Q : Post α}
    (init : x = scan [])
    (step : ∀ i, i < s.size.toNat →
      (body i (scan (xs.take i))).Triple p h hist
        (fun y heap events => heap = h ∧ events = hist ∧ y = scan (xs.take (i + 1))))
    (done : Q (scan xs) h hist) :
    ∃ inv, LoopVC body p s.size.toNat x h hist Q inv := by
  refine ⟨fun i y heap events =>
    heap = h ∧ events = hist ∧ y = scan (xs.take i), ⟨⟨rfl, rfl, init⟩, ?_, ?_⟩⟩
  · rintro i hi _ _ _ ⟨rfl, rfl, rfl⟩
    exact step i hi
  · rintro _ _ _ ⟨rfl, rfl, rfl⟩
    rwa [rep.1, List.take_length]

macro "sys_scan " rep:term " with " f:term : tactic => `(tactic|
  (sys_vcgen using $rep
   refine MLIR.Sys.scan_rule $rep $f rfl ?_ (by grind)
   intro i hi
   sys_vcgen using $rep))

/-- At the next candidate position, the first match is here exactly when
the element passes the predicate. -/
theorem find_at {xs : List UInt32} {p : UInt32 → Bool} {i : Nat}
    (hi : i < xs.length) (pending : i ≤ xs.findIdx p) :
    p xs[i] = true ↔ xs.findIdx p = i := by
  rw [List.findIdx_eq hi]
  refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
  intro j hj
  by_cases hit : xs.findIdx p < xs.length
  · exact ((List.findIdx_eq hit).mp rfl).2 j (by omega)
  · have last := List.findIdx_le_length (xs := xs) (p := p)
    exact List.findIdx_eq_length.mp (by omega) _ (List.getElem_mem _)

def Searching (xs : List UInt32) (p : UInt32 → Bool) (i : Nat) (state : Bool × UInt32) :=
  (state.1 = true ↔ xs.findIdx p < i) ∧ (state.1 = true → state.2.toNat = xs.findIdx p)

scoped grind_pattern find_at => xs.findIdx p, xs[i]
scoped grind_pattern List.findIdx_le_length => xs.findIdx p

theorem find_rule {s : Slice} {h : Heap} {xs : List UInt32}
    (rep : s.Models h xs) (p : UInt32 → Bool)
    {body : Nat → Bool × UInt32 → Sys (Bool × UInt32)} {policy : Policy}
    {x : Bool × UInt32} {hist : History} {Q : Post (Bool × UInt32)}
    (init : x.1 = false)
    (step : ∀ i, i < s.size.toNat → ∀ state, Searching xs p i state →
      (body i state).Triple policy h hist
        (fun y heap events => heap = h ∧ events = hist ∧ Searching xs p (i+1) y))
    (done : ∀ state, Searching xs p xs.length state → Q state h hist) :
    ∃ inv, LoopVC body policy s.size.toNat x h hist Q inv := by
  refine ⟨fun i y heap events => heap = h ∧ events = hist ∧ Searching xs p i y,
    ⟨⟨rfl, rfl, by simp [Searching, init]⟩, ?_, ?_⟩⟩
  · rintro i hi state _ _ ⟨rfl, rfl, inv⟩
    exact step i hi state inv
  · rintro state _ _ ⟨rfl, rfl, inv⟩
    exact done state (rep.1 ▸ inv)

/-- Prove a first-match search with early return. The supplied predicate
defines the index being sought. Any remaining conditions are source-level. -/
macro "sys_find " rep:term " with " pred:term : tactic => `(tactic|
  (sys_vcgen using $rep
   refine MLIR.Sys.find_rule $rep $pred rfl ?_ ?_
   · intro i hi state inv
     sys_vcgen using $rep <;> try grind [MLIR.Sys.Searching]
   · intro state inv
     sys_vcgen <;> try grind [MLIR.Sys.Searching]))

end
end MLIR.Sys
