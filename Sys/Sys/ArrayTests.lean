module
import Sys.ArrayExample
import Sys.Handle
import Sys.Map
meta import Sys.Map
meta import Sys.Eval
meta import Sys.ArrayExample

open MetaCompilation.Runtime

namespace Sys.ArrayTests

def square (x : UInt32) := x * x

example : True := by
  fail_if_success have _ := sys% (x : UInt32) do x.square
  fail_if_success have _ := sys% (x : UInt32) do call square x
  fail_if_success have _ := WordArray.tabulate 4 square
  fail_if_success have _ := WordArray.atIndex (n := 0) ⟨0, by decide⟩
  trivial

-- Mixed argument positions include a reused variable after multiple
-- temporaries. The resulting syntax must agree with explicit bindings.
def combine := sys% (x : UInt32, y : UInt32, z : UInt32, w : UInt32, pick : Bool) do
  if pick then return x + y * z
  return w

def computed := sys% (x : UInt32, y : UInt32) do
  call combine x (x + y) (y * 2) x true

example : computed = (sys% (x : UInt32, y : UInt32) do
    let a := x + y
    let b := y * 2
    let flag := true
    call combine x a b x flag) := rfl

example : computed = (sys% (x : UInt32, y : UInt32) do
    x.combine (x + y) (y * 2) x true) := rfl

example : True := by
  fail_if_success have _ := sys% (x : UInt32) do call square (x + 1)
  fail_if_success have _ := sys% (x : UInt32) do call combine (square x) x x x true
  fail_if_success have _ := sys% (x : UInt32) do x.combine (square x) x x false
  fail_if_success have _ := sys% (x : UInt32) do x.combine 1 2 3 4
  fail_if_success have _ := sys% (x : UInt32) do call combine x 1 2 3 (read x)
  trivial

def four : WordArray 4 := ⟨⟨⟨0⟩, 4⟩, rfl⟩
example : Representation.decode (α := WordArray 4) four.data = some four := rfl
example : Representation.decode (α := WordArray 5) four.data = none := rfl

def select := Tables.build 4 ⟨0, by decide⟩

def twice := (PureFn.swap UInt32 (Option Bool)).andThen (PureFn.swap (Option Bool) UInt32)
example (x : UInt32 × Option Bool) : twice.model x = x := rfl

def projection := sys% (a : WordArray 4) do
  let n ← a.length
  a.get (n - 1)

example : projection = (sys% (a : Slice) do
    let n ← length a
    get a (n - 1)) := rfl

def push := sys% (v : Vec.Handle, x : UInt32) do
  v.Vec.Handle.append x

example : push = (sys% (v : Vec.Handle, x : UInt32) do call Vec.Handle.append v x) := rfl

-- Iterating a slice snapshots the input descriptor even if that mutable
-- local is rebound to a different slice by the loop body.
def rebind := sys% (a : Slice, b : Slice) do
  let mut src := a
  let mut total := 0
  for x in src do
    src := b
    total := total + x
  return total

private def checkRebind : Bool :=
  let ρ : Env [.slice, .slice] := Env.push (t := .slice) (Env.push (t := .slice) Env.empty ⟨⟨1⟩, 0⟩) ⟨⟨0⟩, 2⟩
  let h : Heap := #[some ⟨2, false, fun _ => some 5⟩, some ⟨0, false, fun _ => none⟩]
  match (rebind.eval Policy.reliable.fallback ρ h []).2 with
  | .ok (v, _) => v == 10
  | .error _ => false

#guard checkRebind

private def mappedWords (owned : Bool) (last : Option Word) := do
  let ρ : Env [.slice] := Env.push (t := .slice) Env.empty ⟨⟨1⟩, 2⟩
  let h : Heap := #[some ⟨1, false, fun _ => some 91⟩,
    some ⟨2, owned, fun i => if i = 0 then some 1 else last⟩]
  let (_, after) ← ((Slice.mapInPlace Tables.shift).eval Policy.unrestricted.fallback ρ h []).2
  let (other, _) ← Heap.load 1 ⟨0⟩ 0 after
  let (first, _) ← Heap.load 2 ⟨1⟩ 0 after
  let (second, _) ← Heap.load 2 ⟨1⟩ 1 after
  return (other, first, second, after[1]?.join.map Buffer.owned)

#guard mappedWords true (some 0) matches .ok (91, 39, 7, some true)
#guard mappedWords false (some 2) matches .ok (91, 39, 71, some false)
#guard mappedWords true none matches .error .uninitialized

end Sys.ArrayTests
