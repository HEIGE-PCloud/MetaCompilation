module

import Sys.Syntax
import Sys.Optimize
import Sys.Automation
import Sys.Eval
meta import Sys.Syntax
meta import Sys.Optimize
meta import Sys.Eval

open MetaCompilation.Runtime

namespace Sys.RecursionTests

def result (prog : Program [.u32] .u32) (n : UInt32) : Except Fault UInt32 :=
  (prog.eval Policy.reliable.fallback (Env.push Env.empty n) #[] []).2.map Prod.fst

-- Exactly three live frames, seven invocations. The right subtree has
-- the same available depth as the left one.
def tree := sys% (n : UInt32) recursion_depth 3 : UInt32 do
  if n == 0 then return 1
  let child := n - 1
  let x ← recur child
  let y ← recur child
  return x + y

def empty := sys% (n : UInt32) recursion_depth 0 : UInt32 do return n
def stuck := sys% (n : UInt32) recursion_depth 4 : UInt32 do
  let x ← recur n
  return x + 1

#guard result empty 0 matches .error .assertionFailed
#guard result stuck 0 matches .error .assertionFailed
#guard result tree 0 matches .ok 1
#guard result tree 2 matches .ok 4
#guard result tree 3 matches .error .assertionFailed
#guard result (tree.optimize .empty) 2 matches .ok 4
#guard result (tree.optimize .empty) 3 matches .error .assertionFailed

example : ¬ (stuck.denote (Env.push Env.empty 0)).Safe Policy.reliable #[] :=
  fun safe => safe Policy.reliable.fallback 1 .assertionFailed rfl

open scoped Sys.WordBounds in
def treeSpec : Contract tree Policy.unrestricted where
  pre := fun ρ _ _ => (ρ .here).toNat < 3
  post := fun _ h hist _ after events => after = h ∧ events = hist
  correct := by
    apply Program.recFun_correct (fun (ρ : Env [.u32]) _ _ => (ρ .here).toNat)
    · exact fun _ _ _ => id
    intro self ρ h hist bound ih
    sys_wp
    intro nonzero
    have := of_decide_eq_false nonzero
    sys_recur ih
    rintro _ _ _ ⟨rfl, rfl⟩
    sys_recur ih
    exact fun _ _ _ post => post

-- Each frame observes the writes its descendants made before returning.
def unwind := sys% (cell : Cell, n : UInt32) recursion_depth 4 : UInt32 do
  if n == 0 then
    write cell 1
    return 0
  let subtotal ← recur cell (n - 1)
  let digit ← read cell
  write cell (digit + 1)
  return subtotal * 10 + digit

def digits := sys% (n : UInt32) do
  let c ← alloc
  let answer ← call unwind c n
  free c
  return answer

#guard result digits 3 matches .ok 123
#guard result digits 4 matches .error .assertionFailed

-- An ordinary program cannot invoke a free self-reference. Arity,
-- argument types and the result type are checked against the binder.
example : True := by
  fail_if_success have _ := sys% (n : UInt32) do recur n
  fail_if_success have _ := sys% (n : UInt32) recursion_depth 3 : UInt32 do recur n n
  fail_if_success have _ := sys% (n : UInt32) recursion_depth 3 : UInt32 do recur true
  fail_if_success
    have _ := sys% (n : UInt32) recursion_depth 3 : Bool do
      let x ← recur n
      return x + 1
  trivial

end Sys.RecursionTests
