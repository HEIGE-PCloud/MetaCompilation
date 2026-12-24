module
import MLIR.Sys.ArrayExample
import MLIR.Sys.Handle
meta import MLIR.Sys.ArrayExample

namespace MLIR.Sys.ArrayTests

def square (x : UInt32) := x * x

example : True := by
  fail_if_success have _ := sys% (x : UInt32) do x.square
  fail_if_success have _ := sys% (x : UInt32) do call square x
  fail_if_success have _ := WordArray.tabulate 4 square
  fail_if_success have _ := WordArray.atIndex (n := 0) ⟨0, by decide⟩
  trivial

def four : WordArray 4 := ⟨⟨⟨0⟩, 4⟩, rfl⟩
example : Representation.decode (α := WordArray 4) four.data = some four := rfl
example : Representation.decode (α := WordArray 5) four.data = none := rfl
example : (reprTy (WordArray 4)).lower = SSA.MemRef.vector := rfl

def select := Tables.build 4 ⟨0, by decide⟩
example := compile .p32 (Tables.spec 4 ⟨0, by decide⟩).certify
example := compile .p64 (WordArray.tabulateSpec 0 Tables.element false Policy.unrestricted).certify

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

end MLIR.Sys.ArrayTests
