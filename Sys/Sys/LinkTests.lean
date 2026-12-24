module
import Sys.LinkExample
meta import Sys.LinkExample

open MetaCompilation.Runtime

namespace Sys.LinkTests
open LinkExample

def raw := sys% (x : UInt32, y : UInt32) do foreign remainder x y

private def args (x y : UInt32) : Env [.u32, .u32] := Env.push (Env.push Env.empty y) x

example : raw = remainder.wrapper := rfl

example : ¬raw.wp Policy.unrestricted (args 17 5) #[] [] (fun _ _ _ => True) := by
  intro ok
  have wrong := (ok 0 trivial).1
  contradiction

example : ¬raw.wp policy (args 17 0) #[] [] (fun _ _ _ => True) := by
  intro ok
  have invalid := (ok 0 rfl).1
  contradiction

example : (raw.denote (args 17 5)).run Policy.unrestricted.fallback 2 #[] =
    ([remainder.event 17 5 0], some (.error .foreignContract)) := rfl
example : (raw.denote (args 17 5)).run policy.fallback 2 #[] =
    ([remainder.event 17 5 2], some (.ok (2, #[]))) := rfl

example : (LinkExample.run.denote (args 17 5)).run policy.fallback 3 #[] =
    ([remainder.event 18 5 3, remainder.event 17 5 2], some (.ok (65, #[]))) := rfl

example : True := by
  fail_if_success have _ : Foreign := {name := "bad-name", model := fun _ _ => none}
  fail_if_success have _ := sys% () do foreign UInt32.add 1 2
  trivial

end Sys.LinkTests
