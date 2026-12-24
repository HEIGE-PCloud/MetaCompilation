module
import Sys.Syntax
import Sys.VCGen
import Sys.Eval
meta import Sys.Eval
meta import Sys.Syntax

open MetaCompilation.Runtime
open scoped Sys.WordBounds

namespace Sys.TailRecTests

def result (prog : Program Γ .u32) (ρ : Env Γ) : Except Fault UInt32 :=
  (prog.eval Policy.reliable.fallback ρ #[] []).2.map Prod.fst

def countdown := sys% (n : UInt32) decreasing n do
  if n == 0 then return n
  return recur (n - 1)

example : Contract countdown Policy.unrestricted where
  pre := fun _ _ _ => True
  post := fun _ h hist result after events => result = 0 ∧ after = h ∧ events = hist
  correct := by
    intro ρ h hist _
    unfold countdown
    sys_tailrec (fun _ => True) decreasing (fun x => x.toNat)
    all_goals grind

-- Simultaneous arguments, a shadowed parameter and a return inside a loop.
def swap := sys% (n : UInt32, a : UInt32, b : UInt32) decreasing n do
  if n == 0 then return a
  let n := n - 1
  for i in [:1] do
    if i == 0 then return recur n b a
  return 0

def width := sys% (n : UInt32, acc : UInt32) decreasing n do
  if n == 0 then return acc
  return recur (n >>> 1) (acc + 1)

def update := sys% (cell : Cell, n : UInt32) decreasing n do
  let value ← read cell
  if n == 0 then return value
  write cell (value + n)
  return recur cell (n - 1)

def total := sys% (n : UInt32) do
  let c ← alloc
  write c 0
  let value ← call update c n
  free c
  return value

-- A mistaken comparison with the shadowing n would allow a successful return.
def stuck := sys% (n : UInt32, done : Bool) decreasing n do
  if done then return 1
  let next := n
  let n := n + 1
  return recur next true

def wrapped := sys% (n : UInt32) decreasing (n + 1) do
  if n == 0 then return 1
  return recur (n - 1)

-- The builder independently rejects exhaustion even if a hand-written
-- step omits the surface language's decrease check.
def exhausted : Program [] .u32 :=
  Program.tailRec (.const 0) (.const 1)
    (.ret (.pair (.bool false) (.pair (.const 99) (.const 0))))

#guard result exhausted Env.empty matches .error .assertionFailed
#guard result countdown (Env.push Env.empty 0) matches .ok 0
#guard result countdown (Env.push Env.empty 100) matches .ok 0
#guard result swap (Env.push (Env.push (Env.push Env.empty 9) 5) 3) matches .ok 9
#guard result swap (Env.push (Env.push (Env.push Env.empty 9) 5) 4) matches .ok 5
#guard result width (Env.push (Env.push Env.empty 0) 4294967295) matches .ok 32
#guard result total (Env.push Env.empty 6) matches .ok 21
#guard result stuck (Env.push (Env.push Env.empty false) 2) matches .error .assertionFailed
#guard result wrapped (Env.push Env.empty 4294967295) matches .error .assertionFailed

/-- error: expected one argument per sys parameter -/
#guard_msgs in
#check sys% (x : UInt32, y : UInt32) decreasing x do return recur y

/-- error: unsupported sys expression -/
#guard_msgs in
#check sys% (n : UInt32) do return recur n

/-- error: every recursive path must return -/
#guard_msgs in
#check sys% (x : UInt32) decreasing x do
  if x == 0 then return x

/-- error: unsupported sys expression -/
#guard_msgs in
#check sys% (n : UInt32) decreasing n do
  let x ← do return recur n
  return x

-- A recursive argument must retain the corresponding parameter type.
example : True := by
  fail_if_success
    let bad : Program [.u32] .u32 := sys% (n : UInt32) decreasing n do
      if n == 0 then return n
      return recur true
  trivial

end Sys.TailRecTests
