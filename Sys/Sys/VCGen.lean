module

public import Sys.Automation
public import Sys.TailRec
public import Std.WP
public import Std.Tactic.Do

/-! Lean's verification condition generator can work directly on the denotation
of a typed program. Its precondition is exactly the existing all-prefix triple.
Faults remain invalid and cannot be accepted via an exception postcondition. -/
open MetaCompilation.Runtime

namespace Sys
open Std.WP Lean.Order
@[expose] public section

/-- Every state includes the policy and the complete history of replies. -/
abbrev Assertions := Policy → Heap → History → Prop

instance sysWP {α : Type} : WP (Sys α) α Assertions EStack⟨⟩ where
  trans x := ⟨fun Q _ p h hist => x.Triple p h hist (fun a h' hist' => Q a p h' hist')⟩
  trans_monotone _ := fun _ _ _ _ _ imp p _ _ ok =>
    Sys.Triple.mono ok (fun a h' hist' => imp a p h' hist')

instance : WPMonad Sys Assertions EStack⟨⟩ where
  toWP _ := inferInstance
  pure_le_wp_pure _ _ _ := fun _ _ _ ok => triple_pure ok
  bind_le_wp_bind _ _ _ _ := fun _ _ _ ok => Sys.Triple.bind ok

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

/-- A concrete Bool reply lets vcgen split the success and refusal paths
even though Request.Reply is indexed by the request. -/
@[spec high] theorem allocate_spec (n : UInt32) (Q : Bool → Assertions) :
    ⦃fun p h hist => ∀ r : Bool, p.permits hist (.allocate n) r →
      Q r p h (⟨.allocate n, r⟩ :: hist)⦄ ask (.allocate n) ⦃Q⦄ := by
  constructor
  intro p h hist ok
  exact triple_ask ok

@[spec high] theorem fresh_spec (n : UInt32) (Q : Ref → Assertions) :
    ⦃fun p h hist => Q ⟨h.size⟩ p (h.push (some ⟨n, true, fun _ => none⟩)) hist⦄
      atomic (Heap.alloc n) ⦃Q⦄ := by
  constructor
  intro p h hist ok
  exact triple_atomic rfl ok

@[spec high] theorem release_spec (s : Slice) (Q : Unit → Assertions) :
    ⦃fun p h hist => Heap.dealloc s.size s.base h = .ok ((), h.setIfInBounds s.base.id none) ∧
      Q () p (h.setIfInBounds s.base.id none) hist⦄
      s.release ⦃Q⦄ := by
  constructor
  rintro p h hist ⟨step, ok⟩
  exact triple_atomic step ok

namespace Allocation

theorem release_fresh (h : Heap) (n : UInt32) :
    let after := h.push (some ⟨n, true, fun _ => none⟩)
    Heap.dealloc n ⟨h.size⟩ after = .ok ((), after.setIfInBounds h.size none) ∧
      after.setIfInBounds h.size none = h.push none := by
  simp [Heap.dealloc, Heap.lookup, Bind.bind, Except.bind, Array.setIfInBounds, Array.set_push]

scoped grind_pattern release_fresh => Heap.dealloc n ⟨h.size⟩ (h.push (some ⟨n, true, fun _ => none⟩))

end Allocation

@[spec] theorem check_spec (expected test : Bool) (Q : Unit → Assertions) :
    ⦃fun p h hist => test = expected ∧ Q () p h hist⦄ check expected test ⦃Q⦄ := by
  constructor
  intro p h hist ok
  rw [check, ite_eq_left ok.1]
  exact triple_pure ok.2

@[spec] theorem checkedIntDiv_spec (k : IntKind) (rem : Bool) (x y : BitVec k.bits)
    (Q : BitVec k.bits → Assertions) :
    ⦃fun p h hist => y ≠ 0 ∧ ¬ k.divOverflow x y ∧ Q (k.divResult rem x y) p h hist⦄
      checkedIntDiv k rem x y ⦃Q⦄ := by
  constructor
  rintro p h hist ⟨nz, fits, post⟩
  rw [checkedIntDiv, ite_eq_right nz, ite_eq_right fits]
  exact triple_pure post

@[spec] theorem checkedRem_spec (x y : UInt32) (Q : UInt32 → Assertions) :
    ⦃fun p h hist => y ≠ 0 ∧ Q (x % y) p h hist⦄ checkedRem x y ⦃Q⦄ := by
  constructor
  intro p h hist ok
  rw [checkedRem, ite_eq_right ok.1]
  exact triple_pure ok.2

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
   simp (config := {failIfUnchanged := false}) only [Program.denote, Expr.eval, BoolOp.eval, Env.iter, Env.push]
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

/-- Reduce a loop with a decreasing measure to a local progress obligation.
The measure has to decrease on every back edge, including a continue.
Breaking and returning allow arbitrary final state. -/
theorem while_rule {α : Type} {n : Nat} {x : α} {h : Heap} {hist : History}
    {body : Nat → Bool × α → Sys (Bool × α)} {p : Policy} {Q : Post (Bool × α)}
    (I : Bool → α → Heap → History → Prop) (measure : α → Nat)
    (init : I false x h hist ∧ measure x ≤ n)
    (step : ∀ i, i < n → ∀ stop y heap events, I stop y heap events →
      (body i (stop, y)).Triple p heap events fun z after log =>
        I z.1 z.2 after log ∧ (z.1 = false → stop = false ∧ measure z.2 < measure y))
    (done : ∀ stop y heap events, I stop y heap events →
      (stop = false → measure y = 0) → Q (stop, y) heap events) :
    ∃ inv, LoopVC body p n (false, x) h hist Q inv := by
  refine ⟨fun i z heap events =>
    I z.1 z.2 heap events ∧ (z.1 = false → measure z.2 + i ≤ n),
    ⟨⟨init.1, fun _ => init.2⟩, ?_, ?_⟩⟩
  · rintro i hi ⟨stop, y⟩ heap events ⟨inv, bound⟩
    apply (step i hi stop y heap events inv).mono
    rintro z _ _ ⟨inv', progress⟩
    refine ⟨inv', fun live => ?_⟩
    have ⟨before, lt⟩ := progress live
    have := bound before
    change measure y + i ≤ n at this
    omega
  · rintro ⟨stop, y⟩ heap events ⟨inv, bound⟩
    apply done stop y heap events inv
    intro live
    have := bound live
    change measure y + n ≤ n at this
    omega

/-- Verify a tail-recursive function that preserves heap and history.
The invariant and measure receive arguments in declaration order. -/
macro "sys_tailrec " inv:term " decreasing " measure:term : tactic => `(tactic|
  (refine Sys.Program.tailRec_rule (fun args heap events =>
     heap = _ ∧ events = _ ∧ ($inv : _ → Prop) args) $measure ⟨⟨rfl, rfl, ?_⟩, ?_⟩ ?_
   all_goals first
     | (rintro args heap events ⟨he, ev, hI⟩; subst heap events; sys_vcgen)
     | (simp only [Sys.Expr.eval, Sys.BoolOp.eval, Sys.Env.push]; try grind)))

/-- For loops preserving the heap and request history, supply just a
value invariant and a natural-number measure. -/
macro "sys_while " inv:term " decreasing " measure:term : tactic => `(tactic|
  (sys_vcgen
   refine Sys.while_rule (fun stop y heap events =>
     heap = _ ∧ events = _ ∧ ($inv : Bool → _ → Prop) stop y) $measure ⟨⟨rfl, rfl, ?_⟩, ?_⟩ ?_ ?_
   all_goals first
     | (rintro i hi stop y heap events ⟨he, ev, hI⟩; subst heap events; sys_vcgen)
     | (rintro stop y heap events ⟨he, ev, hI⟩ hzero; subst heap events; sys_vcgen)
     | skip))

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
   refine Sys.scan_rule $rep $f rfl ?_ (by grind)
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

def Searching (xs : List UInt32) (p : UInt32 → Bool) (answer : Nat → α → Prop)
    (i : Nat) (state : Bool × α) :=
  (state.1 = true ↔ xs.findIdx p < i) ∧ (state.1 = true → answer (xs.findIdx p) state.2)

scoped grind_pattern find_at => xs.findIdx p, xs[i]
scoped grind_pattern List.findIdx_le_length => xs.findIdx p

theorem find_rule {s : Slice} {h : Heap} {xs : List UInt32}
    (rep : s.Models h xs) (p : UInt32 → Bool)
    (answer : Nat → α → Prop)
    {body : Nat → Bool × α → Sys (Bool × α)} {policy : Policy}
    {x : Bool × α} {hist : History} {Q : Post (Bool × α)}
    (init : x.1 = false)
    (step : ∀ i, i < s.size.toNat → ∀ state, Searching xs p answer i state →
      (body i state).Triple policy h hist
        (fun y heap events => heap = h ∧ events = hist ∧ Searching xs p answer (i+1) y))
    (done : ∀ state, Searching xs p answer xs.length state → Q state h hist) :
    ∃ inv, LoopVC body policy s.size.toNat x h hist Q inv := by
  refine ⟨fun i y heap events => heap = h ∧ events = hist ∧ Searching xs p answer i y,
    ⟨⟨rfl, rfl, by simp [Searching, init]⟩, ?_, ?_⟩⟩
  · rintro i hi state _ _ ⟨rfl, rfl, inv⟩
    exact step i hi state inv
  · rintro state _ _ ⟨rfl, rfl, inv⟩
    exact done state (rep.1 ▸ inv)

/-- Prove a first-match search with early return. The supplied predicate
defines the index being sought. Any remaining conditions are source-level. -/
macro "sys_find " rep:term " with " pred:term " returning " answer:term : tactic => `(tactic|
  (sys_vcgen using $rep
   refine Sys.find_rule $rep $pred $answer rfl ?_ ?_
   · intro i hi state inv
     sys_vcgen using $rep <;> try grind [Sys.Searching]
   · intro state inv
     sys_vcgen <;> try grind [Sys.Searching]))

macro "sys_find " rep:term " with " pred:term : tactic => `(tactic|
  sys_find $rep with $pred returning (fun i (x : UInt32) => x.toNat = i))

end
end Sys
