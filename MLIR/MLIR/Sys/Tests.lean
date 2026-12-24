module

import MLIR.Sys.VCGen
import MLIR.Sys.Examples
import MLIR.Sys.Parity
import MLIR.Sys.VectorExample
import MLIR.Sys.LinkedExample
import MLIR.Sys.Ownership
import MLIR.Sys.Pool
import MLIR.Sys.Search
meta import MLIR.Sys.Search
import MLIR.Examples

namespace MLIR.Sys.Tests
open MLIR.Sys.Examples

example (p : Policy) (h : Heap) (hist : History) (q : Request) :
    (ask q).Triple p h hist (fun r h' hist' =>
      p.permits hist q r ∧ h' = h ∧ hist' = ⟨q, r⟩ :: hist) := by
  sys_vcgen <;> grind

example (x y : UInt32) (p : Policy) (h : Heap) (hist : History) (safe : y ≠ 0) :
    (checkedDiv x y).Triple p h hist (fun z h' hist' =>
      z = x / y ∧ h' = h ∧ hist' = hist) := by
  fail_if_success (clear safe; sys_vcgen <;> grind)
  sys_vcgen <;> grind

example (p : Policy) (h : Heap) (hist : History) (s : Slice) (xs : List UInt32)
    (input : s.Models h xs) :
    (atomic s.length).Triple p h hist (fun n h' hist' =>
      n.toNat = xs.length ∧ h' = h ∧ hist' = hist) := by
  sys_vcgen
  exact ⟨_, input.length, input.size_eq⟩

example (p : Policy) (h : Heap) (hist : History) (n : Nat) (x : UInt32) :
    (foldFrom (fun _ a => pure a) n 0 x).Triple p h hist (fun a _ _ => a = x) := by
  sys_vcgen
  sys_loop (fun _ a _ _ => a = x)
  · rfl
  · intro i hi a _ _ eq
    exact triple_pure eq
  · grind

def checkBound := sys% (n : UInt32) do
  assert n < 100
  return n + 1

example (ρ : Env [.u32]) (h : Heap) (hist : History) (bound : ρ .here < 100) :
    (checkBound.denote ρ).Triple Policy.unrestricted h hist
      (fun r after events => r = ρ .here + 1 ∧ after = h ∧ events = hist) := by
  unfold checkBound
  fail_if_success (clear bound; sys_vcgen <;> grind)
  sys_vcgen <;> grind

def drain := sys% (n : UInt32) do
  let mut i := n
  while 0 < i decreasing i do
    i := i - 1
  return i

example (ρ : Env [.u32]) (h : Heap) (hist : History) :
    (drain.denote ρ).Triple Policy.unrestricted h hist
      (fun r after events => r = 0 ∧ after = h ∧ events = hist) := by
  unfold drain
  fail_if_success (solve | sys_while (fun _ _ => True) decreasing (fun _ => 0) <;> grind)
  sys_while (fun stop i => stop → i = 0) decreasing (fun i => i.toNat) <;> grind

def selectSlice := sys% (items : Slice, fallback : Slice, key : UInt32) do
  for x in items do
    if x == key then return items
  return fallback

def selectSpec : Contract selectSlice Policy.unrestricted where
  pre := fun ρ h _ => ∃ xs, (ρ .here).Models h xs
  post := fun ρ h hist result after events =>
    after = h ∧ events = hist ∧ ∀ xs, (ρ .here).Models h xs →
      result = if xs.findIdx (· == ρ (.there (.there .here))) < xs.length
        then ρ .here else ρ (.there .here)
  correct := by
    rintro ρ h hist ⟨xs, rep⟩
    unfold selectSlice
    sys_find rep with (· == ρ (.there (.there .here))) returning (fun _ v => v = ρ .here)

example := Sys.compile .p32 selectSpec.certify
example := Sys.compile .p64 selectSpec.certify

def findSmall := sys% (xs : Slice) do
  let n ← length xs
  for i in [:n] do
    let x ← get xs i
    if x < 32 then return i
  return n

example (ρ : Env [.slice]) (h : Heap) (hist : History)
    (rep : (ρ .here).Models h xs) :
    (findSmall.denote ρ).Triple Policy.unrestricted h hist
      (fun a heap events => heap = h ∧ events = hist ∧
        a.toNat = xs.findIdx (fun x => decide (x < 32))) := by
  unfold findSmall
  fail_if_success (solve | sys_find rep with (fun x => decide (x < 31)))
  sys_find rep with (fun x => decide (x < 32))

def scanWords := sys% (words : Slice) do
  let mut sum := 0
  for x in words do
    sum := sum + x
  return sum

def sumModel (xs : List UInt32) := xs.foldl (· + ·) 0
def wrongSumModel (xs : List UInt32) := xs.foldl (· - ·) 0

example (ρ : Env [.slice]) (h : Heap) (hist : History)
    (rep : (ρ .here).Models h xs) :
    (scanWords.denote ρ).Triple Policy.unrestricted h hist
      (fun a heap events => heap = h ∧ events = hist ∧ a = sumModel xs) := by
  unfold scanWords Program.assign
  fail_if_success (sys_scan rep with wrongSumModel <;> grind [wrongSumModel, sumModel])
  sys_scan rep with sumModel <;> grind [sumModel]

-- Regression tests for the library patterns. Unrelated heaps must stay distinct.
example (s : Slice) (h : Heap) (xs ys : List UInt32) (hx : s.Models h xs)
    (hy : s.Models h ys) (i : Nat) (hi : i < s.size.toNat) :
    xs = ys ∧ i < ys.length ∧ (UInt32.ofNat i).toNat = i := by grind

example (s : Slice) (h k : Heap) (xs ys : List UInt32) (hx : s.Models h xs)
    (hy : s.Models k ys) (same : h = k) : xs = ys := by
  fail_if_success (clear same; grind)
  grind

open scoped WordBounds in
example (x : UInt32) (ok : x ≠ 0) : (x - 1).toNat = x.toNat - 1 := by
  fail_if_success (clear ok; grind)
  grind

example (p : Cell) (n : UInt32) :
    increment.denote (Env.push (Env.push Env.empty n) p) =
      (do
        let old ← p.read
        let newValue := old + n
        p.write newValue
        return old : Sys UInt32) := by
  simp [increment, Program.denote, Expr.eval, Env.push, Program.read, Program.write, Cell.read, Cell.write]

def square (x : UInt32) := x * x

/-- error: unsupported sys expression -/
#guard_msgs in
#check sys% (x : UInt32) do return square x

/-- error: unsupported sys action -/
#guard_msgs in
#check sys% (x : UInt32) do
  let y ← square x
  return y

/-- error: unknown sys variable -/
#guard_msgs in
#check sys% () do return square

-- The generated context also enforces operand types.
example : True := by
  fail_if_success have _ := sys% (n : UInt32) do read n
  trivial

/-- error: sys literal must fit in UInt32 -/
#guard_msgs in
#check sys% () do return 4294967296

/-- error: duplicate sys argument -/
#guard_msgs in
#check sys% (x : UInt32, x : Cell) do return x

/-- error: sys return must be last -/
#guard_msgs in
#check sys% (x : UInt32) do
  return x
  return 0

example : ((roundTrip.denote (Env.push Env.empty 5)).run Policy.reliable.fallback 2 #[]).2 =
    some (.ok (25, #[none])) := by rfl

-- One request is already visible when the return is still beyond the budget.
example (n : UInt32) :
    (roundTrip.denote (Env.push Env.empty n)).run Policy.reliable.fallback 1 #[] =
      ([⟨.allocate 1, true⟩], none) := rfl

theorem roundTrip_correct (n : UInt32) :
    (roundTrip.denote (Env.push Env.empty n)).Triple Policy.reliable #[] []
      (fun x h hist => x = square n ∧ h = #[none] ∧ hist = [⟨.allocate 1, true⟩]) := by
  unfold roundTrip
  sys_wp
  exact ⟨by intro no; contradiction, fun _ => ⟨_, rfl, _, _, rfl, rfl, rfl⟩⟩

private def refuse : Policy.unrestricted.Handler
  | _, .allocate _ => ⟨false, trivial⟩
  | _, .foreign .. => ⟨0, trivial⟩
  | _, .call _ _ h => ⟨.ok (0, h), trivial⟩

example (n : UInt32) :
    ¬ (roundTrip.denote (Env.push Env.empty n)).Safe Policy.unrestricted #[] :=
  fun safe => safe refuse 2 .allocationFailed rfl

example : ¬ (quotient.program.denote (Env.push (Env.push Env.empty 0) 42)).Safe
    Policy.unrestricted #[] := fun safe => safe Policy.unrestricted.fallback 1 .divisionByZero rfl

-- A guard can make an otherwise invalid read unreachable.
def guarded := sys% (p : Cell, enabled : Bool) do
  if enabled then read p else return 7

example : (guarded.function .p64).eval ᵖ[SSA.View.vector ⟨0⟩ 1, 0] #[] =
    .ok (ᵖ[7], #[]) := rfl

example : (guarded.function .p64).eval ᵖ[SSA.View.vector ⟨0⟩ 1, 1] #[] =
    .error .invalidRef := rfl

def chooseCell := sys% (left : Cell, right : Cell, x : UInt32) do
  let p ← if x < 3 then return left else return right
  write p (x - 1)

private def twoCells : Heap := #[some ⟨1, false, fun _ => some 7⟩, some ⟨1, false, fun _ => some 9⟩]

private def writeResult (x : Word) := do
  let (_, h) ← (chooseCell.function .p32).eval
    ᵖ[SSA.View.vector ⟨0⟩ 1, SSA.View.vector ⟨1⟩ 1, x] twoCells
  let (a, _) ← Heap.load 1 ⟨0⟩ 0 h
  let (b, _) ← Heap.load 1 ⟨1⟩ 0 h
  return (a, b)

example : writeResult 0 = .ok (4294967295, 9) := rfl
example : writeResult 3 = .ok (7, 2) := rfl

/-- error: sys return must be last -/
#guard_msgs in
#check sys% (x : UInt32) do
  if x == 0 then return 1 else return 2
  return 3

example : True := by
  fail_if_success have _ := sys% (x : UInt32) do
    if x < 2 then return true else return x
  trivial

-- Explicit call syntax still requires a typed source function.
example : True := by
  fail_if_success have _ := sys% (x : UInt32) do call square x
  fail_if_success have _ := sys% (x : UInt32) do call increment x x
  fail_if_success have _ := sys% (p : Cell) do call increment p
  trivial

-- The largest portable four-byte extent fits just below the signed
-- 32-bit index limit. The next word requires a 64-bit index.
example : Fits .p32 (a := .slice) ⟨⟨0⟩, 536870911⟩ := by unfold Fits; decide
example : ¬ Fits .p32 (a := .slice) ⟨⟨0⟩, 536870912⟩ := by unfold Fits; decide
example : Fits .p64 (a := .slice) ⟨⟨0⟩, 4294967295⟩ := by unfold Fits; decide

def unchecked := sys% (s : Slice, i : UInt32) do get s i

example : ¬ (unchecked.denote (Env.push (t := .slice) (Env.push (t := .u32) Env.empty 1) ⟨⟨0⟩, 1⟩)).Safe
    Policy.unrestricted twoCells := fun safe => safe Policy.unrestricted.fallback 1 .outOfBounds rfl

example : ¬ (unchecked.denote (Env.push (t := .slice) (Env.push (t := .u32) Env.empty 0) ⟨⟨0⟩, 2⟩)).Safe
    Policy.unrestricted twoCells := fun safe => safe Policy.unrestricted.fallback 1 .wrongSize rfl

def fill := sys% (s : Slice, n : UInt32) do
  fold n () fun i acc => do
    set s i (i + 42)

example : (fill.function .p32).eval ᵖ[SSA.View.vector ⟨0⟩ 1, 2] twoCells =
    .error .outOfBounds := rfl

example : (fill.function .p32).eval ᵖ[SSA.View.vector ⟨0⟩ 1, 0] twoCells =
    .ok (ᵖ[], twoCells) := rfl

/-- error: duplicate sys loop binder -/
#guard_msgs in
#check sys% () do fold 10 0 fun i i => do return i

-- Shifts follow UInt32 semantics, even where a raw MLIR shift is poison.
def shift := sys% (n : UInt32) do return 1 <<< n
example : (shift.function .p32).eval ᵖ[32] #[] = .ok (ᵖ[1], #[]) := rfl
example : (shift.function .p64).eval ᵖ[63] #[] = .ok (ᵖ[2147483648], #[]) := rfl

private def runSearch (xs : Array UInt32) (key : UInt32) : Option UInt32 := do
  let s : Slice := ⟨⟨0⟩, xs.size.toUInt32⟩
  let ρ : Env [.slice, .u32] := Env.push (t := .slice) (Env.push Env.empty key) s
  let h : Heap := #[some ⟨s.size, false, fun i => xs[i]?.map UInt32.toBitVec⟩]
  let some (.ok (i, _)) := ((Search.search.denote ρ).run Policy.unrestricted.fallback 1 h).2
    | none
  return i

#guard runSearch #[] 0 == some 0
#guard runSearch #[1, 1, 1, 4] 1 == some 0
#guard runSearch #[1, 2, 2, 3] 2 == some 1
#guard runSearch #[0, 4, 4294967295] 4294967295 == some 2
#guard runSearch #[1, 3, 4, 5] 2 == some 4

-- Arithmetic, guarded memory and loop rules all operate on source obligations.
def readWithin := sys% (s : Slice, i : UInt32) do
  let n ← length s
  if i < n then get s i else return 0

example (ρ : Env [.slice, .u32]) (h : Heap) (xs : List UInt32) (rep : (ρ .here).Models h xs) :
    (readWithin.denote ρ).Triple Policy.unrestricted h [] (fun _ h' _ => h' = h) := by
  unfold readWithin
  sys_wp
  sys_slice rep
  constructor
  · intro; sys_slice rep
  · intro; rfl

example (ρ : Env [.slice]) (h : Heap) (xs : List UInt32) (rep : (ρ .here).Models h xs) :
    (MLIR.Sys.Examples.sum.denote ρ).Triple Policy.unrestricted h [] (fun _ h' _ => h' = h) := by
  unfold MLIR.Sys.Examples.sum
  sys_wp
  sys_slice rep
  sys_loop (fun _ _ h' _ => h' = h)
  · rfl
  · rintro i hi x _ ev rfl
    sys_wp
    sys_slice rep
  · intros; assumption

example (i : UInt32) (hi : i < 4294967295) : i < i + 1 := by sys_bounds

example (ρ : Env [.u32, .u32]) (h : Heap) :
    ((sys% (x : UInt32, y : UInt32) do
      if y == 0 then return 0 else checkedDiv x y).denote ρ).Triple Policy.unrestricted h []
      (fun _ heap _ => heap = h) := by
  sys_auto

-- A missing bound stays a source goal, and unrestricted division cannot
-- receive a certificate by running the tactic.
example : True := by
  fail_if_success
    have _ : ∀ i : UInt32, i < i + 1 := by intro i; sys_bounds
  fail_if_success
    have _ : ∀ ρ h, (quotient.program.denote ρ).Triple Policy.unrestricted h []
        (fun _ _ _ => True) := by
      intro ρ h
      unfold quotient
      sys_auto
  trivial

def uninitialized := sys% () do
  let p ← alloc
  read p

def stale := sys% () do
  let p ← alloc
  write p 1
  free p
  read p

example : ¬ (uninitialized.denote Env.empty).Safe Policy.reliable #[] :=
  fun safe => safe Policy.reliable.fallback 2 .uninitialized rfl

example : ¬ (stale.denote Env.empty).Safe Policy.reliable #[] :=
  fun safe => safe Policy.reliable.fallback 2 .invalidRef rfl

-- The same semantic domain includes the infinite counter from Phase 1.
example (x : Word) (h : Heap) :
    (ofMachine MLIR.Examples.counter (MLIR.Examples.increment x)).Safe Policy.reliable h :=
  (safe_ofMachine ..).mpr (MLIR.Examples.counter_safe x h)

example (x : Word) (h : Heap) :
    ¬ (ofMachine MLIR.Examples.counter (MLIR.Examples.increment x)).Terminates Policy.reliable h := by
  intro terminates
  obtain ⟨n, a, heap, done⟩ := terminates Policy.reliable.fallback
  rw [run_ofMachine, (MLIR.Examples.counter.diverges_iff _).mp (MLIR.Examples.counter_diverges x h) n] at done
  contradiction

section LinkedLists

example (s : Slice) (h : Heap) (xs : List Linked.Node) (x y : UInt32) (p : UInt32) :
    ¬ Linked.Models s h (⟨p, x⟩ :: ⟨p, y⟩ :: xs) := by
  intro bad
  have := Linked.acyclic bad.2
  simp at this

example (s : Slice) (h : Heap) (xs : List Linked.Node) (x : UInt32) :
    ¬ Linked.Models s h (⟨0, x⟩ :: xs) := by
  intro bad
  exact (Linked.node_iff.mp bad.2.2.1).1.nonzero rfl

example (s : Slice) (h : Heap) (x : UInt32) :
    ¬ Linked.Models s h [⟨2, x⟩] := by
  intro bad
  exact absurd (Linked.node_iff.mp bad.2.2.1).1.1 (by change ¬ (2 : UInt32).toNat % 2 = 1; decide)

example : ¬ Linked.FitsArena .p32 268435456 := by unfold Linked.FitsArena; decide
example : Linked.FitsArena .p32 268435455 := by unfold Linked.FitsArena; decide

-- A root that names a node outside this arena faults on traversal.
example : ¬ (Linked.digest.denote (Env.push (t := .slice) (Env.push (t := .u32)
    Env.empty 1) ⟨⟨0⟩, 3⟩)).Safe Policy.unrestricted
    #[some ⟨3, true, fun _ => some 5⟩] :=
  fun safe => safe Policy.unrestricted.fallback 1 .outOfBounds rfl

-- A free list must have a head. Retaining requires room in the count
-- and releasing requires a positive count.
example (ρ : Env [.slice]) (h : Heap) (hist : History)
    (empty : Linked.Models (ρ .here) h []) : ¬ Pool.exercise.pre ρ h hist := by
  rintro ⟨x, xs, nonempty⟩
  have := Linked.chain_unique empty.2 nonempty.2 (Linked.word_unique empty.1 nonempty.1)
  contradiction

example (ρ : Env [.slice, .u32]) (x : Linked.Node) (xs : List Linked.Node) (h : Heap) :
    ¬ (Pool.retainSpec x xs 4294967295 Policy.reliable).pre ρ h [] :=
  fun ok => absurd ok.2.2.2 (by decide)

example (ρ : Env [.slice, .u32]) (x : Linked.Node) (xs : List Linked.Node) (h : Heap) :
    ¬ (Pool.dropSpec x xs 0 Policy.reliable).pre ρ h [] :=
  fun ok => absurd ok.2.2 (by decide)

end LinkedLists

section Vector

example (n : UInt32) :
    ¬ (Vec.make.denote (Env.push Env.empty n)).Safe Policy.unrestricted #[] :=
  fun safe => safe refuse 2 .allocationFailed rfl

example : (allocator .p32).permits [] (.allocate 536870911) true := rfl
example : (allocator .p64).permits [] (.allocate 4294967295) true := rfl

example : ¬ (Vec.make.denote (Env.push Env.empty 536870912)).Safe (allocator .p32) #[] :=
  fun safe => safe (allocator .p32).fallback 2 .allocationFailed rfl

example : ¬ Vec.CanGrow .p32 268435456 := by unfold Vec.CanGrow; decide
example : ¬ Vec.CanGrow .p64 2147483648 := by unfold Vec.CanGrow; decide
example : Vec.CanGrow .p64 2147483647 := by unfold Vec.CanGrow; decide

example : ¬ (Vec.dispose.denote (Env.push (t := .slice) Env.empty ⟨⟨0⟩, 0⟩)).Safe Policy.reliable
    #[some ⟨0, false, fun _ => none⟩] :=
  fun safe => safe Policy.reliable.fallback 1 .notOwned rfl

def doubleFree := sys% () do
  let v ← allocSlice 0
  release v
  release v

example : ¬ (doubleFree.denote Env.empty).Safe Policy.reliable #[] :=
  fun safe => safe Policy.reliable.fallback 2 .invalidRef rfl

def staleAfterPush := sys% () do
  let v ← allocSlice 1
  set v 0 42
  let n := 1
  let x := 17
  call Vec.push v n x
  get v 0

example : ¬ (staleAfterPush.denote Env.empty).Safe Policy.reliable #[] :=
  fun safe => safe Policy.reliable.fallback 3 .invalidRef rfl

def spareAfterPush := sys% () do
  let v ← allocSlice 2
  let n := 0
  let x := 17
  let dst ← call Vec.push v n x
  get dst 1

example : ¬ (spareAfterPush.denote Env.empty).Safe Policy.reliable #[] :=
  fun safe => safe Policy.reliable.fallback 2 .uninitialized rfl

end Vector

section Separation
open MLIR.Sys.Sep

example (s : Slice) : View.Disjoint ⟨s, 0, 1, 8⟩ ⟨s, 8, 1, 4⟩ := by sys_borrow

example (s : Slice) : View.Disjoint ⟨s, 2, 1, 0⟩ ⟨s, 1, 1, 4⟩ := by sys_borrow

example (s : Slice) : (View.evens s).Disjoint (View.odds s) := by
  fail_if_success sys_borrow
  exact View.parity s

example (s : Slice) : ¬ View.Disjoint ⟨s, 0, 1, 8⟩ ⟨s, 7, 1, 4⟩ := by
  intro apart
  exact apart 7 (by change 7 < 8; decide) 0 (by change 0 < 4; decide) rfl

example (r : Location → Prop) : (Permission.shared r).Compatible (.shared r) :=
  Permission.shared_compatible _ _

example (r : Location → Prop) (member : r l) :
    ¬ (Permission.exclusive r).Compatible (.shared r) :=
  fun overlap => overlap.1 l member member

example (s : Slice) (i : UInt32) (old : Option Word) (x : UInt32) (owned : Bool)
    (h : Heap) (pointed : (point .exclusive s i owned old).holds h) :
    (atomic (s.store i x)).Safe Policy.unrestricted h :=
  (write_rule s i x owned old _ [] h pointed).safe

-- Retaining a token while lending a word is legal. Reclaiming the
-- entire allocation while that borrow remains framed is not.
example (s : Slice) (w : Assertion) :
    (Resource.token s).Compatible (Resource.borrow w) :=
  Resource.token_lend s w

example (s : Slice) (i : UInt32) (hi : i < s.size) (w : Option Word) :
    ¬ (Resource.whole s).Compatible (Resource.borrow (point .shared s i true w)) := by
  intro ok
  exact (Resource.compatible_whole.mp ok).1 ⟨s.base, i.toNat⟩ rfl
    ⟨rfl, UInt32.lt_iff_toNat_lt.mp hi⟩

example (r : Ref) (h : Heap) :
    ¬ ((Resource.token ⟨r, 0⟩).sep (Resource.token ⟨r, 0⟩)).Holds h :=
  fun both => Resource.token_unique _ _ rfl (Resource.sep_iff.mp both).1

end Separation
end MLIR.Sys.Tests
