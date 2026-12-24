module

import Sys.Syntax
import Sys.Eval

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

end Sys.IntegerTests
