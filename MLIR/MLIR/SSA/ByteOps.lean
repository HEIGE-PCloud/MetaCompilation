module
public import MLIR.SSA.Core
public import MLIR.ByteRefinement
public import MetaCompilation.Runtime.Transfer

/-! LLVM dialect operations for allocation-relative byte pointers. Only
nonnegative, signed-representable offsets are supported. -/
open MetaCompilation.Runtime

namespace MLIR.SSA.LLVM
@[expose] public section

abbrev sizeTy (t : Target) : Ty := .int t.bits (by cases t <;> decide)

def pointerAdd (t : Target) (p : Pointer) (i : BitVec t.bits) : Except Fault Pointer :=
  let offset := p.offset + i.toNat
  if offset < t.limit then .ok ⟨p.base, offset⟩ else .error .indexOverflow

def gep (t : Target) : Op t [.ptr, sizeTy t] [.ptr] 0 ByteHeap :=
  .simple (fun ᵖ[p, i] m => do return (ᵖ[← pointerAdd t p i], m))
    fun ᵖ[p, i] =>
      s!"llvm.getelementptr {p}[{i}] : (!llvm.ptr, i{t.bits}) -> !llvm.ptr, i8"

inductive Intrinsic where
  | memcpy
  | memmove

def Intrinsic.name : Intrinsic → String
  | .memcpy => "memcpy"
  | .memmove => "memmove"

def Intrinsic.eval : Intrinsic → ByteHeap → Region → Region → Except Fault ByteHeap
  | .memcpy => ByteHeap.memcpy
  | .memmove => ByteHeap.memmove

def transfer (t : Target) (op : Intrinsic) : Op t [.ptr, .ptr, sizeTy t] [] 0 ByteHeap :=
  .simple (fun ᵖ[d, s, n] m => do
    let dst : Region := ⟨d.base, d.offset, n.toNat⟩
    let src : Region := ⟨s.base, s.offset, n.toNat⟩
    if dst.limit ≥ t.limit ∨ src.limit ≥ t.limit then .error .indexOverflow
    else return (.nil, ← op.eval m dst src))
    fun xs => s!"\"llvm.intr.{op.name}\"({operands xs}) " ++
      "<{isVolatile = false}> : " ++ tuple [.ptr, .ptr, sizeTy t] ++ " -> ()"

end
end MLIR.SSA.LLVM
