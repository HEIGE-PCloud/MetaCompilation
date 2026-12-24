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

def remainder := sys% (a : UInt32, b : UInt32) do
  checkedRem (a + 1) (b - 1)

#guard word remainder (Env.push (Env.push Env.empty 6) 12) == some 3
#guard word remainder (Env.push (Env.push Env.empty 1) 12) == none

def countdown := sys% (n : UInt32) do
  let mut i := n
  while 0 < i decreasing i do
    i := i - 1
    if i == 3 then continue
    -- A shadowing declaration must not replace the outer measure.
    let i := n
    assert i == n
  return i

def mixed := sys% (n : UInt32) do
  let mut i := n
  for j in [:2] do
    while 0 < i decreasing i do
      if i == 7 then return i + j
      if i == 4 then break
      i := i - 1
      continue
    i := i + 1
  return i

def zeroMeasure := sys% (n : UInt32) do
  while 0 < n decreasing 0 do
    break
  return n

def stalled := sys% (n : UInt32) do
  let mut i := n
  while 0 < i decreasing i do
    if i == 1 then continue
    i := i - 1
  return i

def exhausted := sys% () do
  let mut i := 1
  while true decreasing i do
    i := i - 1
  return i

def failedCheck := sys% () do
  assert 2 < 1
  return 9

def assertionFailed (prog : Program Γ .u32) (ρ : Env Γ) : Bool :=
  match (prog.eval Policy.reliable.fallback ρ #[] []).2 with
  | .error .assertionFailed => true
  | _ => false

#guard word countdown (Env.push Env.empty 0) == some 0
#guard word countdown (Env.push Env.empty 10) == some 0
#guard word mixed (Env.push Env.empty 9) == some 7
#guard word mixed (Env.push Env.empty 6) == some 5
#guard word zeroMeasure (Env.push Env.empty 0) == some 0
#guard assertionFailed zeroMeasure (Env.push Env.empty 1)
#guard assertionFailed stalled (Env.push Env.empty 3)
#guard assertionFailed exhausted Env.empty
#guard assertionFailed failedCheck Env.empty

/-- error: sys while needs a decreasing UInt32 measure -/
#guard_msgs in
#check sys% () do
  while true do break

def firstLarge := sys% (n : UInt32) do
  for i in [:n] do
    if 5 < i then return i
  return 99

def nestedReturn := sys% (n : UInt32) do
  let mut total := 0
  for i in [:n] do
    if i == 0 then continue
    for j in [:n] do
      if i == 3 then return total + j
      if j == 2 then break
      total := total + 1
    if i == 4 then break
  return total + 10

def branchReturn := sys% (n : UInt32) do
  if n < 5 then
    for j in [:n] do
      return j + 4
  return 23

def optionReturn := sys% (n : UInt32) do
  for i in [:n] do
    if i == 0 then continue
    return some i
  return none UInt32

def localReturn := sys% () do
  let mut sum := 0
  for i in [:3] do
    let v ← if i == 0 then return 1 else return i
    sum := sum + v
  return sum

#guard (optionReturn.eval Policy.reliable.fallback (Env.push Env.empty 4) #[] []).2.toOption.map
  (fun result => result.1) == some (1, 1)
#guard (optionReturn.eval Policy.reliable.fallback (Env.push Env.empty 1) #[] []).2.toOption.map
  (fun result => result.1) == some (0, 0)

#guard word firstLarge (Env.push Env.empty 0) == some 99
#guard word firstLarge (Env.push Env.empty 7) == some 6
#guard word firstLarge (Env.push Env.empty 4294967295) == some 6

-- Data-dependent loops should take time proportional to the number
-- of live steps, even for a large initial measure.
def halve := sys% (n : UInt32) do
  let mut x := n
  let mut count := 0
  while 0 < x decreasing x do
    count := count + 1
    x := x >>> 1
  return count

#guard word halve (Env.push Env.empty 4294967295) == some 32

#guard word nestedReturn (Env.push Env.empty 4) == some 4
#guard word nestedReturn (Env.push Env.empty 3) == some 14
#guard word branchReturn (Env.push Env.empty 1) == some 4
#guard word branchReturn (Env.push Env.empty 0) == some 23
#guard word branchReturn (Env.push Env.empty 5) == some 23
#guard word localReturn Env.empty == some 4

example : True := by
  fail_if_success have _ := sys% (n : UInt32) do
    for i in [:n] do
      if i == 0 then return true
    return 0
  trivial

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

def jumps := sys% () do
  let mut count := 0
  let mut total := 0
  for i in [:8] do
    if i == 1 then continue
    if i == 5 then break
    count := count + 1
    total := total + i
  return count * 100 + total

def nested := sys% () do
  let mut n := 0
  for i in [:5] do
    if i == 4 then break
    for j in [:7] do
      if j == 1 then break
      n := n + i
  return n

-- Reading the second cell would fault. No implicit load may run after break.
def firstOnly := sys% () do
  let s ← allocSlice 2
  set s 0 19
  let mut first := 0
  for x in s do
    first := x
    break
  release s
  return first

def skipFault := sys% () do
  for i in [:3] do
    if i == 0 then continue
    let q ← checkedDiv 8 i
    if q == 4 then break
  return 21

#guard word jumps Env.empty == some 409
#guard word nested Env.empty == some 6
#guard word firstOnly Env.empty == some 19
#guard word skipFault Env.empty == some 21

/-- error: expected a sys loop -/
#guard_msgs in
#check sys% () do break

/-- error: expected a sys loop -/
#guard_msgs in
#check sys% () do continue

/-- error: unreachable statement after loop jump -/
#guard_msgs in
#check sys% () do
  for i in [:5] do
    break
    let x := 1

-- Stop recognition checks both the tested variable and the returned state.
-- A similar-looking flag or a different payload must not end a loop.
abbrev Control := Ty.prod .bool .u32
abbrev LoopBody := Program [.u32, Control, Control] Control
def state : Expr [.u32, Control, Control] Control := .var (.there .here)
def other : Expr [.u32, Control, Control] Control := .var (.there (.there .here))
def stopped (body : LoopBody) : Bool :=
  body.stop.test (t := .p64) (encode .p64 (a := Control) (true, 7))

#guard stopped (.branch (.fst state) (.ret state) (.ret other))
#guard !stopped (.branch (.fst other) (.ret state) (.ret other))
#guard !stopped (.branch (.fst state) (.ret other) (.ret state))

-- An inert branch permits stopping even when the skipped body would fault.
#guard match SSA.Range.iterate (a := .prod SSA.flag SSA.word) (t := .p32)
    .first (fun _ _ => .error .divisionByZero) (2^32 - 1) 0 ᵖ[(1, 7)] #[] with
  | .ok (ᵖ[(_, v)], _) => v == 7
  | .error _ => false

end MLIR.Sys.FlowTests
