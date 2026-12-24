module
public import MLIR.SSA.Core

open MetaCompilation.Runtime

namespace MLIR.SSA.Arith
@[expose] public section

def const (w : Nat) (x : BitVec w) (ok : 0 < w ∧ w < 2^24 := by decide) :
    Op t [] [.int w ok] 0 σ :=
  .simple (fun _ h => .ok (ᵖ[x], h)) fun _ => s!"arith.constant {x.toNat} : i{w}"

def index (x : BitVec t.bits) : Op t [] [.index] 0 σ :=
  .simple (fun _ h => .ok (ᵖ[x], h)) fun _ => s!"arith.constant {x.toNat} : index"

def remWord : Op t [word, word] [word] 0 σ :=
  .simple (fun ᵖ[x, y] h => if y = 0 then .error .divisionByZero else .ok (ᵖ[x % y], h))
    fun xs => "arith.remui " ++ operands xs ++ " : i32"

def shlWord : Op t [word, word] [word] 0 σ :=
  .simple (fun ᵖ[x, y] h => if y.toNat < 32 then .ok (ᵖ[x <<< y], h) else .error .poison)
    fun xs => "arith.shli " ++ operands xs ++ " : i32"

theorem shlWord_mod (x y : Word) (h : σ) (run) :
    (shlWord (t := t)).eval ᵖ[x, y % 32] run h = .ok (ᵖ[x <<< (y % 32)], h) := by
  have small : (y % 32).toNat < 32 := by
    rw [BitVec.toNat_umod]
    exact Nat.mod_lt _ (by decide : 0 < 32)
  simp only [shlWord, Op.simple, small, ite_true]

def shrWord : Op t [word, word] [word] 0 σ :=
  .simple (fun ᵖ[x, y] h => if y.toNat < 32 then .ok (ᵖ[x >>> y], h) else .error .poison)
    fun xs => "arith.shrui " ++ operands xs ++ " : i32"

theorem shrWord_mod (x y : Word) (h : σ) (run) :
    (shrWord (t := t)).eval ᵖ[x, y % 32] run h = .ok (ᵖ[x >>> (y % 32)], h) := by
  have small : (y % 32).toNat < 32 := by
    rw [BitVec.toNat_umod]
    exact Nat.mod_lt _ (by decide : 0 < 32)
  simp only [shrWord, Op.simple, small, ite_true]

def toIndex : Op t [word] [.index] 0 σ :=
  .simple (fun ᵖ[x] h => .ok (ᵖ[BitVec.ofNat t.bits x.toNat], h))
    fun xs => "arith.index_castui " ++ operands xs ++ " : i32 to index"

def ofIndex : Op t [.index] [word] 0 σ :=
  .simple (fun ᵖ[x] h => .ok (ᵖ[BitVec.ofNat 32 x.toNat], h))
    fun xs => "arith.index_castui " ++ operands xs ++ " : index to i32"

inductive Binary where
  | add | sub | mul | divu | band | bor | bxor

def Binary.name : Binary → String
  | .add => "addi"
  | .sub => "subi"
  | .mul => "muli"
  | .divu => "divui"
  | .band => "andi"
  | .bor => "ori"
  | .bxor => "xori"

def Binary.apply (op : Binary) (x y : BitVec w) : Except Fault (BitVec w) :=
  match op with
  | .add => .ok (x + y)
  | .sub => .ok (x - y)
  | .mul => .ok (x * y)
  | .band => .ok (x &&& y)
  | .bor => .ok (x ||| y)
  | .bxor => .ok (x ^^^ y)
  | .divu => if y = 0 then .error .divisionByZero else .ok (x / y)

def binary (op : Binary) (w : Nat) (ok : 0 < w ∧ w < 2^24 := by decide) :
    Op t [.int w ok, .int w ok] [.int w ok] 0 σ :=
  .simple (fun ᵖ[x, y] h => do return (ᵖ[← op.apply x y], h))
    fun xs => s!"arith.{op.name} {operands xs} : i{w}"

def indexBinary (op : Binary) : Op t [.index, .index] [.index] 0 σ :=
  .simple (fun ᵖ[x, y] h => do return (ᵖ[← op.apply x y], h))
    fun xs => s!"arith.{op.name} {operands xs} : index"

inductive Comparison where
  | eq | ult

def Comparison.name : Comparison → String
  | .eq => "eq"
  | .ult => "ult"

def Comparison.test (op : Comparison) (x y : BitVec w) : Bool :=
  match op with
  | .eq => decide (x = y)
  | .ult => decide (x.toNat < y.toNat)

def cmp (op : Comparison) (w : Nat) (ok : 0 < w ∧ w < 2^24 := by decide) :
    Op t [.int w ok, .int w ok] [flag] 0 σ :=
  .simple (fun ᵖ[x, y] h => .ok (ᵖ[if op.test x y then 1 else 0], h))
    fun xs => s!"arith.cmpi {op.name}, {operands xs} : i{w}"

def ult : Op t [.index, .index] [flag] 0 σ :=
  .simple (fun ᵖ[x, y] h => .ok (ᵖ[if x.toNat < y.toNat then 1 else 0], h))
    fun xs => s!"arith.cmpi ult, {operands xs} : index"

end
end MLIR.SSA.Arith
