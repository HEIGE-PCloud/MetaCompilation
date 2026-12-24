module
import Sys.WindowExample
meta import Sys.WindowExample

open MetaCompilation.Runtime

namespace Sys.Loan.Tests

-- Access a disjoint word while the mutable window is live, then return
-- ownership of the complete allocation to its caller for deallocation.
def localWindow := sys% (a : UInt32) do
  let s ← allocSlice 2
  set s 1 a
  let w ← borrowMut s 0 1
  poke w 0 3
  let y ← get s 1
  let x ← peek w 0
  release s
  return x + y

theorem checked : Checked localWindow Policy.reliable
    (fun _ _ => True) (fun ρ h x after _ => x = 3 + ρ .here ∧ after = h.push none) := by
  unfold localWindow
  sys_check

-- Both of these writes are ordinary, defined stores in the interpreter.
-- Only the second order respects the shared borrow.
def early := sys% () do
  let s ← allocSlice 1
  set s 0 2
  let w ← borrow s 0 1
  let alias := w
  set s 0 7
  peek alias 0

def late := sys% () do
  let s ← allocSlice 1
  set s 0 2
  let w ← borrow s 0 1
  let alias := w
  let x ← peek alias 0
  set s 0 7
  return x

example : Checked late Policy.reliable (fun _ _ => True) (fun _ _ x _ _ => x = 2) := by
  unfold late
  sys_check

private inductive Report where
  | fault (reason : Fault)
  | clear
  | conflict (opening site : Nat)
  deriving DecidableEq, Repr

private def conflict (code : Program [] t) : Report :=
  match (code.analyze Policy.reliable.fallback Env.empty #[]).2 with
  | .error f => .fault f
  | .ok ((_, st), _) => match st.conflict with
    | none => .clear
    | some c => .conflict c.opening c.site

#guard conflict early == .conflict 1 2
#guard conflict late == .clear

-- A stopped loop preserves the live loan and precisely the accesses
-- before the break, even if billions of iterations were available.
def loopConflict := sys% () do
  let s ← allocSlice 1
  set s 0 2
  let w ← borrow s 0 1
  for i in [:4294967295] do
    set s 0 i
    break
  peek w 0

#guard conflict loopConflict == .conflict 1 2

example : ¬ Checked early Policy.reliable (fun _ _ => True) (fun _ _ _ _ _ => True) := by
  intro ok
  obtain ⟨_, _, _, _, seen, _, clean, _⟩ := ok.trace (ρ := Env.empty) (h := #[])
    trivial Policy.reliable.fallback
  have clear : conflict early = .clear := by simp [conflict, seen, clean]
  exact (by decide : conflict early ≠ .clear) clear

-- A descendant keeps the entire ancestor loan alive after copying it
-- out of a callee. The root is available again after the descendant's use.
def returned := sys% () do
  let s ← allocSlice 2
  let i := 0
  let w ← call Windows.right s i
  set s 0 2
  poke w 0 9
  get s 1

#guard conflict returned == .conflict 0 2

def parentWrite := sys% () do
  let s ← allocSlice 2
  let w ← borrowMut s 0 2
  let sub ← narrow w 1 1
  poke w 1 0
  poke sub 0 1

def siblingWrite := sys% () do
  let s ← allocSlice 2
  let w ← borrowMut s 0 2
  let sub ← narrow w 1 1
  poke w 0 0
  poke sub 0 1
  poke w 1 3

#guard conflict parentWrite == .conflict 1 2
#guard conflict siblingWrite == .clear

def dangling := sys% () do
  let s ← allocSlice 0
  let w ← borrow s 0 0
  release s
  return w

#guard conflict dangling == .conflict 0 1

def conditional := sys% (flag : Bool) do
  let s ← allocSlice 2
  let a ← borrowMut s 0 1
  let b ← borrowMut s 1 1
  let chosen ← if flag then return a else return b
  set s 0 9
  poke chosen 0 3

private def branchConflict (flag : Bool) :=
  match (conditional.analyze Policy.reliable.fallback (Env.push Env.empty flag) #[]).2 with
  | .error _ => true
  | .ok ((_, st), _) => st.conflict.isSome

#guard branchConflict true
#guard !(branchConflict false)

def loop := sys% () do
  let s ← allocSlice 1
  let w ← borrowMut s 0 1
  let carried ← fold 3 w fun i acc => do
    poke acc 0 i
    return acc
  set s 0 9
  peek carried 0

#guard conflict loop == .conflict 0 4

def emptyEnd := sys% () do
  let s ← allocSlice 2
  let w ← borrow s 2 0
  let result ← width w
  release s
  return result

example : Checked emptyEnd Policy.reliable (fun _ _ => True)
    (fun _ h n after _ => n = 0 ∧ after = h.push none) := by
  unfold emptyEnd
  sys_check

def badRange := sys% () do
  let s ← allocSlice 2
  borrow s 4294967295 2

def badChild := sys% () do
  let s ← allocSlice 8
  let w ← borrowMut s 1 2
  narrow w 1 2

def badAccess := sys% () do
  let s ← allocSlice 8
  let w ← borrowMut s 0 2
  poke w 2 3

def twoReaders := sys% () do
  let s ← allocSlice 3
  set s 1 5
  let a ← borrow s 0 2
  let b ← borrow s 1 2
  let x ← peek a 1
  let y ← peek b 0
  release s
  return x + y

#guard conflict badRange == .fault .outOfBounds
#guard conflict badChild == .fault .outOfBounds
#guard conflict badAccess == .fault .outOfBounds
#guard conflict twoReaders == .clear

example : Checked twoReaders Policy.reliable (fun _ _ => True)
    (fun _ h n after _ => n = 10 ∧ after = h.push none) := by
  unfold twoReaders
  sys_check

-- Type checking excludes deallocation through windows and upgrading
-- shared permission, including after narrowing.
example : True := by
  fail_if_success have _ := sys% (w : WindowMut) do release w
  fail_if_success have _ := sys% (w : Window) do poke w 0 1
  fail_if_success
    have _ := sys% (w : Window) do
      let v ← narrow w 0 1
      poke v 0 7
  trivial

-- An unused sibling in a pair cannot prolong a loan. Reusing exactly
-- the first field after writing through the owner is still a conflict.
def firstField := sys% () do
  let s ← allocSlice 2
  set s 0 2
  set s 1 3
  let a ← borrow s 0 1
  let b ← borrow s 1 1
  let windows := (a, b)
  set s 0 7
  peek (fst windows) 0

def secondField := sys% () do
  let s ← allocSlice 2
  set s 0 2
  set s 1 3
  let a ← borrow s 0 1
  let b ← borrow s 1 1
  let windows := (a, b)
  set s 0 7
  peek (snd windows) 0

#guard conflict firstField == .conflict 2 4
#guard conflict secondField == .clear

-- A write made by a deeper frame can invalidate a loan held by its caller.
def overwrite := sys% (s : Slice, n : UInt32) recursion_depth 2 : Unit do
  if n == 0 then
    set s 0 7
  else
    recur s (n - 1)

def acrossFrames := sys% () do
  let s ← allocSlice 1
  set s 0 2
  let w ← borrow s 0 1
  let n := 1
  call overwrite s n
  peek w 0

#guard conflict acrossFrames == .conflict 1 2

end Sys.Loan.Tests
