module
import MLIR.Sys.Iteration
meta import MLIR.Sys.Iteration
namespace MLIR.Sys.FlowTests

def shadow := sys% (a : UInt32, cond : Bool) do
  let mut x := a
  if cond then
    x := x + 1
    let x := 9
    let mut y := x
    y := y + 3
  else
    let mut x := 0
    x := x + 2
  return x

def early := sys% (x : UInt32, y : UInt32) do
  let mut n := 2
  if x == 0 then
    if y == 0 then return 1 else return 0
  else
    n := x
  n ← checkedDiv y n
  return n + 5

def tagged := sys% (n : Option UInt32, x : UInt32) do
  let mut v := x
  match n with
  | none => return v
  | some x => v := v + x
  return v * 2

def triangle := sys% (n : UInt32) do
  let mut total := 0
  for i in [0:n] do
    for j in [:i] do
      total := total + j
  return total

def sample := sys% () do
  let mut s ← allocSlice 3
  for i in [:3] do
    set s i (i + 1)
  let mut x ← get s 0
  for y in s do x := x * y
  release s
  return x

def word (prog : Program Γ .u32) (ρ : Env Γ) : Option UInt32 :=
  match (prog.eval Policy.reliable.fallback ρ #[] []).2 with
  | .ok (x, _) => some x
  | .error _ => none

#guard word shadow (Env.push (Env.push Env.empty true) 6) == some 7
#guard word shadow (Env.push (Env.push Env.empty false) 6) == some 6
#guard word early (Env.push (Env.push Env.empty 0) 0) == some 1
#guard word early (Env.push (Env.push Env.empty 12) 0) == some 0
#guard word early (Env.push (Env.push Env.empty 12) 3) == some 9
#guard word tagged (Env.push (Env.push Env.empty 5) (Representation.pack (some (7 : UInt32)))) == some 24
#guard word tagged (Env.push (Env.push Env.empty 5) (Representation.pack (none : Option UInt32))) == some 5
#guard word triangle (Env.push Env.empty 0) == some 0
#guard word triangle (Env.push Env.empty 5) == some 10
#guard word sample Env.empty == some 6

/-- error: expected a mutable sys local in this block -/
#guard_msgs in
#check sys% (x : UInt32) do
  x := 3
  return x

/-- error: return from a sys for loop is unsupported -/
#guard_msgs in
#check sys% (n : UInt32) do
  for i in [:n] do return i
  return 0

example : True := by
  fail_if_success have _ := sys% () do
    let mut x := 2
    x := false
    return x
  fail_if_success have _ := sys% (n : UInt32) do
    let mut x := 7
    if n == 0 then
      let x := 1
      x := 2
    return x
  fail_if_success have _ := sys% (n : UInt32) do
    let mut x := 0
    let _y ← fold n 0 fun i acc => do
      x := i
      return acc
    return x
  trivial

end MLIR.Sys.FlowTests
