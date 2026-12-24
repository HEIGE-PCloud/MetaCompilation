module
public import MLIR.SSA.Core

namespace MLIR.SSA.Arith
@[expose] public section

def const (w : Nat) (x : BitVec w) (ok : 0 < w ∧ w < 2^24 := by decide) :
    Op t [] [.int w ok] :=
  .simple (fun _ h => .ok (ᵖ[x], h)) fun _ => s!"arith.constant {x.toNat} : i{w}"

def index (x : BitVec t.bits) : Op t [] [.index] :=
  .simple (fun _ h => .ok (ᵖ[x], h)) fun _ => s!"arith.constant {x.toNat} : index"

inductive Binary where
  | add | sub | mul | divu

def Binary.name : Binary → String
  | .add => "addi"
  | .sub => "subi"
  | .mul => "muli"
  | .divu => "divui"

def Binary.apply (op : Binary) (x y : BitVec w) : Except Fault (BitVec w) :=
  match op with
  | .add => .ok (x + y)
  | .sub => .ok (x - y)
  | .mul => .ok (x * y)
  | .divu => if y = 0 then .error .divisionByZero else .ok (x / y)

def binary (op : Binary) (w : Nat) (ok : 0 < w ∧ w < 2^24 := by decide) :
    Op t [.int w ok, .int w ok] [.int w ok] :=
  .simple (fun ᵖ[x, y] h => do return (ᵖ[← op.apply x y], h))
    fun xs => s!"arith.{op.name} {operands xs} : i{w}"

def indexBinary (op : Binary) : Op t [.index, .index] [.index] :=
  .simple (fun ᵖ[x, y] h => do return (ᵖ[← op.apply x y], h))
    fun xs => s!"arith.{op.name} {operands xs} : index"

def ult : Op t [.index, .index] [flag] :=
  .simple (fun ᵖ[x, y] h => .ok (ᵖ[if x.toNat < y.toNat then 1 else 0], h))
    fun xs => s!"arith.cmpi ult, {operands xs} : index"

end
end MLIR.SSA.Arith
