module

public import Sys.Target.MLIR.Pass
public import Sys.QueueNative
public import Sys.VM
public import Sys.Transpose
public import Sys.ByteAccess
public import Sys.StoredExample
public import Sys.Matrix
public import Sys.FusionExample
public import Sys.SpecializeExample
public import Sys.OptimizeExample

/-! Select the MLIR implementation of each certified example here.
The programs, proofs and source transformations are independent of emission. -/
open MetaCompilation.Runtime MLIR Sys.Target.MLIR
@[expose] public section

namespace Sys.Queue
def pushCompiled (t : SSA.Target) :=
  Sys.Target.MLIR.compile t (Contract.snapshots (fun pair : List UInt32 × List UInt32 => pushSpec pair.1 pair.2)).certify

def popCompiled (t : SSA.Target) :=
  Sys.Target.MLIR.compile t (Contract.snapshots (fun triple : List UInt32 × List UInt32 × UInt32 =>
    popSpec triple.1 triple.2.1 triple.2.2)).certify

def advanceCompiled (t : SSA.Target) := Sys.Target.MLIR.compile t advanceSpec.certify
end Sys.Queue

namespace Sys.VM
def compiled (t : SSA.Target) := Sys.Target.MLIR.compile t (Contract.snapshots lookupSpec).certify
end Sys.VM

namespace Sys.GPU
def compiled (t : SSA.Target) :=
  Sys.Target.MLIR.compile t (Contract.snapshots (fun x : Matrix.Data × Bool => spec x.1 x.2)).certify
end Sys.GPU

namespace Sys.ByteAccess
def compiled (order : Endian) (t : SSA.Target) :=
  Sys.Target.MLIR.compile t (exchangeSpec order (fallibleAllocator t)).certify
end Sys.ByteAccess

namespace Sys.StoredExample
def compiled (t : SSA.Target) := Sys.Target.MLIR.compile t (spec (allocator t)).certify
def writeCompiled (t : SSA.Target) := Sys.Target.MLIR.compile t (writeSample (allocator t)).certify
def readCompiled (t : SSA.Target) :=
  Sys.Target.MLIR.compile t (Contract.snapshots (fun x => readSpec x (allocator t))).certify
end Sys.StoredExample

namespace Sys.Matrix
namespace Kernel
def compiled (kernel : Kernel layout) (t : SSA.Target) :=
  Sys.Target.MLIR.compile t (kernel.checked (fallibleAllocator t)).certify

end Kernel

def compiled (layout : Layout) (t : SSA.Target) := (scalar layout).compiled t
end Sys.Matrix

namespace Sys.Moments
open Reduction
def compiled (t : SSA.Target) :=
  compileReplacement t spec.certify ((fuse (.var .here) first second).bind _)
end Sys.Moments

namespace Sys.Scratch
def compiled (t : SSA.Target) := compileReplacement t spec.certify specialization
end Sys.Scratch

namespace Sys.OptimizeExample
def baseline (t : SSA.Target) := Sys.Target.MLIR.compile t spec.certify
def optimized (t : SSA.Target) := compileOptimized t spec.certify optimize
end Sys.OptimizeExample

end
