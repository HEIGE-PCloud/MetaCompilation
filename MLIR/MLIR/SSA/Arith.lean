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

inductive Shift where
  | left | logical | arithmetic

def Shift.name : Shift → String
  | .left => "shli"
  | .logical => "shrui"
  | .arithmetic => "shrsi"

def Shift.apply (dir : Shift) (x y : BitVec w) : BitVec w :=
  match dir with
  | .left => x <<< y
  | .logical => x >>> y
  | .arithmetic => x.sshiftRight' y

def shift (dir : Shift) (w : Nat) (ok : 0 < w ∧ w < 2^24 := by decide) :
    Op t [.int w ok, .int w ok] [.int w ok] 0 σ :=
  .simple (fun ᵖ[x, y] h => if y.toNat < w then .ok (ᵖ[dir.apply x y], h) else .error .poison)
    fun xs => s!"arith.{dir.name} {operands xs} : i{w}"

def remu (w : Nat) (ok : 0 < w ∧ w < 2^24 := by decide) :
    Op t [.int w ok, .int w ok] [.int w ok] 0 σ :=
  .simple (fun ᵖ[x, y] h => if y = 0 then .error .divisionByZero else .ok (ᵖ[x % y], h))
    fun xs => s!"arith.remui {operands xs} : i{w}"

/-- The signed quotient truncates toward zero. A signed remainder has
the sign of the dividend. Neither operation admits min / -1. -/
def signedDiv (rem : Bool) (w : Nat) (ok : 0 < w ∧ w < 2^24 := by decide) :
    Op t [.int w ok, .int w ok] [.int w ok] 0 σ :=
  .simple (fun ᵖ[x, y] h =>
    if y = 0 then .error .divisionByZero
    else if x = BitVec.intMin w ∧ y = -1 then .error .poison
    else .ok (ᵖ[if rem then x.srem y else x.sdiv y], h))
    fun xs => s!"arith.{if rem then "remsi" else "divsi"} {operands xs} : i{w}"

theorem shift_mod (x y : BitVec w) (dir : Shift) (ok : 0 < w ∧ w < 2^24)
    (fits : w < 2^w) (h : σ) (regions) :
    (shift (t := t) dir w ok).eval ᵖ[x, y % BitVec.ofNat w w] regions h =
      .ok (ᵖ[dir.apply x (y % BitVec.ofNat w w)], h) := by
  have small : (y % BitVec.ofNat w w).toNat < w := by
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    exact Nat.mod_lt _ ok.1
  simp only [shift, Op.simple, small, ite_true]

abbrev remWord : Op t [word, word] [word] 0 σ := remu 32
abbrev shlWord : Op t [word, word] [word] 0 σ := shift .left 32
abbrev shrWord : Op t [word, word] [word] 0 σ := shift .logical 32

theorem shlWord_mod (x y : Word) (h : σ) (run) :
    (shlWord (t := t)).eval ᵖ[x, y % 32] run h = .ok (ᵖ[x <<< (y % 32)], h) :=
  shift_mod x y .left (by decide) (by decide) h run

theorem shrWord_mod (x y : Word) (h : σ) (run) :
    (shrWord (t := t)).eval ᵖ[x, y % 32] run h = .ok (ᵖ[x >>> (y % 32)], h) :=
  shift_mod x y .logical (by decide) (by decide) h run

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

/-- Extend or truncate a signless register. Reinterpreting a register
at the same width needs no instruction. -/
def resize (w v : Nat) (signed : Bool) (_diff : w ≠ v := by decide)
    (src : 0 < w ∧ w < 2^24 := by decide) (dst : 0 < v ∧ v < 2^24 := by decide) :
    Op t [.int w src] [.int v dst] 0 σ :=
  let name := if v < w then "trunci" else if signed then "extsi" else "extui"
  .simple (fun ᵖ[x] h =>
    .ok (ᵖ[if w < v ∧ signed then x.signExtend v else x.setWidth v], h))
    fun xs => s!"arith.{name} {operands xs} : i{w} to i{v}"

theorem resize_eval (x : BitVec w) (signed : Bool) (diff : w ≠ v)
    (src : 0 < w ∧ w < 2^24) (dst : 0 < v ∧ v < 2^24) (h : σ) (regions) :
    (resize (t := t) w v signed diff src dst).eval ᵖ[x] regions h =
      .ok (ᵖ[if signed then x.signExtend v else x.setWidth v], h) := by
  by_cases smaller : w < v
  · simp [resize, Op.simple, smaller]
  · simp [resize, Op.simple, smaller, BitVec.signExtend_eq_setWidth_of_le x (Nat.le_of_not_lt smaller)]

inductive Comparison where
  | eq | ult | slt

def Comparison.name : Comparison → String
  | .eq => "eq"
  | .ult => "ult"
  | .slt => "slt"

def Comparison.test (op : Comparison) (x y : BitVec w) : Bool :=
  match op with
  | .eq => decide (x = y)
  | .ult => decide (x.toNat < y.toNat)
  | .slt => x.slt y

def cmp (op : Comparison) (w : Nat) (ok : 0 < w ∧ w < 2^24 := by decide) :
    Op t [.int w ok, .int w ok] [flag] 0 σ :=
  .simple (fun ᵖ[x, y] h => .ok (ᵖ[if op.test x y then 1 else 0], h))
    fun xs => s!"arith.cmpi {op.name}, {operands xs} : i{w}"

def ult : Op t [.index, .index] [flag] 0 σ :=
  .simple (fun ᵖ[x, y] h => .ok (ᵖ[if x.toNat < y.toNat then 1 else 0], h))
    fun xs => s!"arith.cmpi ult, {operands xs} : index"

end
end MLIR.SSA.Arith
