module

public import Sys.Representation
public meta import Lean.Elab.Term

/-! Resolve overloaded Sys operators once, while building the typed tree.
The result contains just the original word constructors or their fixed-width
counterparts, so source proofs can still reduce by constructor equations. -/
namespace Sys
@[expose] public section

class inductive Numeric : Ty → Type where
  | word : Numeric .u32
  | fixed (k : IntKind) : Numeric (.int k)

attribute [instance] Numeric.word Numeric.fixed

-- Fields and function signatures retain the projection `reprTy α`.
-- Give typeclass search keys for these as well as plain Ty constructors.
instance : Numeric (reprTy UInt32) := Numeric.word
instance : Numeric (reprTy UInt8) := Numeric.fixed .u8
instance : Numeric (reprTy UInt16) := Numeric.fixed .u16
instance : Numeric (reprTy UInt64) := Numeric.fixed .u64
instance : Numeric (reprTy Int8) := Numeric.fixed .i8
instance : Numeric (reprTy Int16) := Numeric.fixed .i16
instance : Numeric (reprTy Int32) := Numeric.fixed .i32
instance : Numeric (reprTy Int64) := Numeric.fixed .i64

namespace Numeric

def op [num : Numeric a] (which : IntOp) : Expr Γ a → Expr Γ a → Expr Γ a :=
  match num with
  | .fixed _ => Expr.intOp which
  | .word => match which with
    | .add => Expr.add
    | .sub => Expr.sub
    | .mul => Expr.mul
    | .band => Expr.band
    | .bor => Expr.bor
    | .bxor => Expr.bxor

def shift [num : Numeric a] (left : Bool) : Expr Γ a → Expr Γ a → Expr Γ a :=
  match num with
  | .fixed _ => Expr.intShift left
  | .word => if left then Expr.shl else Expr.shr

def cmp [num : Numeric a] (equal : Bool) : Expr Γ a → Expr Γ a → Expr Γ .bool :=
  match num with
  | .fixed _ => Expr.intCmp equal
  | .word => if equal then Expr.eq else Expr.lt

def neg [num : Numeric a] : Expr Γ a → Expr Γ a :=
  match num with
  | .fixed k => Expr.intOp .sub (.integer k 0)
  | .word => Expr.sub (.const 0)

def complement [num : Numeric a] : Expr Γ a → Expr Γ a :=
  match num with
  | .fixed k => Expr.intOp .bxor (.integer k (-1))
  | .word => Expr.bxor (.const 0xffffffff)

def cast (b : Ty) [dst : Numeric b] [src : Numeric a] : Expr Γ a → Expr Γ b :=
  match src, dst with
  | .word, .word => fun x => x
  | .word, .fixed k => Expr.fromWord k
  | .fixed _, .word => Expr.toWord
  | .fixed _, .fixed k => Expr.intCast k

def division [num : Numeric a] (rem : Bool) : Expr Γ a → Expr Γ a → Program Γ a δ :=
  match num with
  | .fixed _ => Program.intDiv rem
  | .word => if rem then Program.checkedRem else Program.checkedDiv

end Numeric

class inductive ScalarEq : Ty → Type where
  | flag : ScalarEq .bool
  | number (num : Numeric a) : ScalarEq a

instance : ScalarEq .bool := .flag
instance : ScalarEq (reprTy Bool) := .flag
instance [num : Numeric a] : ScalarEq a := .number num

def ScalarEq.eq [s : ScalarEq a] : Expr Γ a → Expr Γ a → Expr Γ .bool :=
  match s with
  | .flag => Expr.logic .eq
  | .number num => letI := num; Numeric.cmp true

open Lean Elab Term in
elab "sys_arith% " e:term : term <= expected => do
  let x ← elabTermEnsuringType e expected
  let result ← Meta.whnf x
  if result.getAppFn.isMVar then tryPostpone
  return result

end
end Sys
