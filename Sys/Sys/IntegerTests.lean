module

import Sys.Syntax
import Sys.Constants
import Sys.Eval
import Sys.VCGen

open MetaCompilation.Runtime
namespace Sys.IntegerTests

def shift := sys% (x : Int8, n : Int8) do
  return intCast Int64 (x >>> n)

def mix := sys% (x : UInt16) do
  let mask := (255 : UInt16)
  let low := intCast UInt8 (x &&& mask)
  let high := intCast UInt8 (x >>> (8 : UInt16))
  return (low ^^^ high) ||| (128 : UInt8)

def signedLess := sys% (x : Int32) do
  return x < (-1 : Int32)

def maxWord := sys% () do
  return (18446744073709551615 : UInt64) + (1 : UInt64)

def wrap := sys% () do
  return ((-128 : Int8) - (1 : Int8)) == (127 : Int8)

def narrow := sys% () do
  let x := intCast UInt32 (-1 : Int16)
  return intCast UInt16 (intCast Int32 x)

example : maxWord.denote Env.empty = pure 0 := rfl
example : wrap.denote Env.empty = pure true := rfl
example : narrow.eval Policy.reliable.fallback Env.empty #[] [] = ([], .ok (65535, #[])) := rfl
example : signedLess.denote (Env.push Env.empty 0x80000000) = pure true := rfl
example : mix.eval Policy.reliable.fallback (Env.push Env.empty 0xabc0) #[] [] =
    ([], .ok (0xeb, #[])) := rfl
example : shift.denote (Env.push (Env.push Env.empty 255) 128) = pure (-1) := rfl
example : shift.denote (Env.push (Env.push Env.empty 8) 128) = pure (-128) := rfl

/-- error: sys literal must fit in Int8 -/
#guard_msgs in
#check sys% () do return (128 : Int8)

/-- error: sys literal must fit in Int64 -/
#guard_msgs in
#check sys% () do return (-9223372036854775809 : Int64)

/-- error: sys literal must fit in UInt16 -/
#guard_msgs in
#check sys% () do return (-1 : UInt16)

example : True := by
  fail_if_success have _ := sys% (x : Int8, y : UInt8) do return x + y
  fail_if_success have _ := sys% (x : Int8, y : Int16) do return x * y
  fail_if_success have _ := sys% (x : Bool) do return intCast UInt32 x
  fail_if_success have _ := sys% (x : UInt32) do return intCast Slice x
  trivial

def inRange := sys% (x : Int8) do
  return (-3 : Int8) ≤ x && x <= (4 : Int8) && x ≠ (0 : Int8)

def outside := sys% (x : UInt32) do
  return x > 20 || !(x >= 5) || (x ≥ 10 && x != 12)

def flags := sys% (x : Bool, y : Bool) do
  return (x ^^ y) == !(x == y)

def complement := sys% (x : UInt64) do return ~~~x
def negMin := sys% (x : Int8) do return -x

example : inRange.denote (Env.push Env.empty (-3)) = pure true := rfl
example : inRange.denote (Env.push Env.empty (-4)) = pure false := rfl
example : inRange.denote (Env.push Env.empty 0) = pure false := rfl
example : outside.denote (Env.push Env.empty 12) = pure false := rfl
example : outside.denote (Env.push Env.empty 4) = pure true := rfl
example : flags.denote (Env.push (Env.push Env.empty true) false) = pure true := rfl
example : complement.denote (Env.push Env.empty 0) = pure (-1) := rfl
example : negMin.denote (Env.push Env.empty 128) = pure 128 := rfl
example : (Expr.logic (Γ := []) .or (.bool false) (.negate (.bool false))).simplify =
    .bool true := rfl

example : True := by
  fail_if_success have _ := sys% (x : Int8, y : UInt8) do return x != y
  fail_if_success have _ := sys% (x : Bool, y : Bool) do return x > y
  fail_if_success have _ := sys% (x : Bool, y : UInt32) do return x && y
  fail_if_success have _ := sys% (x : Bool) do return x == 0
  fail_if_success have _ := sys% (x : Bool) do return -x
  fail_if_success have _ := sys% (x : UInt32) do return !x
  trivial

def signedQ := sys% (x : Int8, y : Int8) do checkedDiv x y
def signedR := sys% (x : Int8, y : Int8) do x.checkedRem y
def unsignedR := sys% (x : UInt64, y : UInt64) do checkedRem x y

private def run (f : Program [.int .i8, .int .i8] (.int .i8)) (x y : BitVec 8) :=
  f.eval Policy.unrestricted.fallback (Env.push (Env.push Env.empty y) x) #[] []

example : run signedQ (-7) 3 = ([], .ok (-2, #[])) := rfl
example : run signedR (-7) 3 = ([], .ok (-1, #[])) := rfl
example : run signedR 7 (-3) = ([], .ok (1, #[])) := rfl
example : run signedQ 128 (-1) = ([], .error .poison) := rfl
example : run signedR 128 (-1) = ([], .error .poison) := rfl
example : run signedQ 1 0 = ([], .error .divisionByZero) := rfl
example : unsignedR.eval Policy.unrestricted.fallback
    (Env.push (Env.push Env.empty 0) 42) #[] [] = ([], .error .divisionByZero) := rfl

def guarded := sys% (x : Int16, y : Int16) do
  if y == (0 : Int16) then return (0 : Int16)
  if y == (-1 : Int16) then return (0 : Int16) - x
  let a ← checkedDiv x y
  let b ← checkedRem x y
  return a + b

example (ρ : Env [.int .i16, .int .i16]) :
    (guarded.denote ρ).Triple Policy.unrestricted h hist (fun _ _ _ => True) := by
  unfold guarded
  sys_vcgen <;> sys_int

example (ρ : Env [.int .i16, .int .i16]) :
    (guarded.denote ρ).Triple Policy.unrestricted h hist (fun _ _ _ => True) := by
  unfold guarded
  sys_wp <;> sys_int

example : True := by
  fail_if_success
    have _ : (signedQ.denote (Env.push (Env.push Env.empty (-1)) 128)).Triple
        Policy.unrestricted #[] [] (fun _ _ _ => True) := by
      unfold signedQ
      sys_wp <;> sys_int
  fail_if_success have _ := sys% (x : Int32, y : UInt32) do checkedDiv x y
  trivial

-- The two independent fault conditions reduce to one source guard.
def safeQuotient := sys% (x : Int16, y : Int16) do
  if y == (0 : Int16) || (x == (-32768 : Int16) && y == (-1 : Int16)) then
    return (0 : Int16)
  checkedDiv x y

example (ρ : Env [.int .i16, .int .i16]) :
    (safeQuotient.denote ρ).Triple Policy.unrestricted h hist (fun _ _ _ => True) := by
  unfold safeQuotient
  sys_vcgen <;> sys_int

end Sys.IntegerTests
