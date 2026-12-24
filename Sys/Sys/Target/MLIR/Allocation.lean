module
public import MLIR.SSA.MemRef
public import MetaCompilation.Runtime.Effects

open MetaCompilation.Runtime MLIR

namespace Sys
open SSA
@[expose] public section

/-- The allocator may consult replies to earlier requests. This state is
part of the semantics only. It adds no registers to the emitted ABI. -/
structure World where
  heap : Heap
  history : History
  grant : History → UInt32 → Bool

def World.ofHandler {p : Policy} (handler : p.Handler) (heap : Heap) (history : History) : World :=
  ⟨heap, history, fun events n => (handler events (.allocate n)).val⟩

/-- Lift a heap operation without changing its printer or recording a request. -/
def onHeap (op : SSA.Op t I O) : SSA.Op t I O 0 World where
  region := op.region
  eval xs _ w := do
    let (ys, heap) ← op.eval xs (fun i => Fin.elim0 i) w.heap
    return (ys, {w with heap})
  render := op.render

/-- Ordinary allocation can only succeed on certified paths. Record that
success so later requests see the same history as the source. -/
def granted : SSA.Op t [.index] [MemRef.vector] 0 World where
  region := MemRef.alloc (t := t) |>.region
  eval xs _ w := do
    let (ys, heap) ← MemRef.alloc.eval xs (fun i => Fin.elim0 i) w.heap
    let event : Event := ⟨.allocate (UInt32.ofNat (xs.get .here).toNat), true⟩
    return (ys, {w with heap, history := event :: w.history})
  render := MemRef.alloc (t := t) |>.render

/-- Test the allocator's actual pointer before exposing a slice to user
code. The descriptor uses the target's index width. Only the success
continuation can name the memref, even for a zero-length request. -/
def tryAllocDefs (t : Target) : String :=
  let index := "i" ++ toString t.bits
  let desc := "!llvm.struct<(ptr, ptr, " ++ index ++ ", array<1 x " ++ index ++
    ">, array<1 x " ++ index ++ ">)>"
  let size := match t with
    | .p32 => "%size = arith.trunci %bytes : i64 to i32"
    | .p64 => ""
  let amount := match t with | .p32 => "%size" | .p64 => "%bytes"
  let count := match t with | .p32 => "%n" | .p64 => "%wide"
  let text := r#"
  // A refused allocation is observable even if its buffer is immediately freed.
  llvm.func @malloc(INDEX) -> !llvm.ptr attributes {passthrough = ["nobuiltin"]}
  func.func private @sys$try_alloc(%n: i32) -> (i1, memref<?xi32>) {
    %wide = arith.extui %n : i32 to i64
    %four = arith.constant 4 : i64
    %bytes = arith.muli %wide, %four : i64
    %limit = arith.constant LIMIT : i64
    %fits = arith.cmpi ult, %bytes, %limit : i64
    %null = llvm.mlir.zero : !llvm.ptr
    %ptr = scf.if %fits -> (!llvm.ptr) {
      SIZE
      %raw = llvm.call @malloc(AMOUNT) : (INDEX) -> !llvm.ptr
      scf.yield %raw : !llvm.ptr
    } else {
      scf.yield %null : !llvm.ptr
    }
    %ok = llvm.icmp "ne" %ptr, %null : !llvm.ptr
    %one = arith.constant 1 : INDEX
    %zero = arith.constant 0 : INDEX
    %len = arith.select %ok, COUNT, %zero : INDEX
    %d0 = llvm.mlir.zero : DESC
    %d1 = llvm.insertvalue %ptr, %d0[0] : DESC
    %d2 = llvm.insertvalue %ptr, %d1[1] : DESC
    %d3 = llvm.insertvalue %len, %d2[3, 0] : DESC
    %d4 = llvm.insertvalue %one, %d3[4, 0] : DESC
    %buf = builtin.unrealized_conversion_cast %d4 : DESC to memref<?xi32>
    return %ok, %buf : i1, memref<?xi32>
  }
"#
  let substitutions := [("LIMIT", toString t.limit), ("INDEX", index), ("DESC", desc),
    ("SIZE", size), ("COUNT", count), ("AMOUNT", amount)]
  substitutions.foldl (fun body (key, value) => body.replace key value) text

def tryAllocOp : SSA.Op t [word] [flag, MemRef.vector] 0 World where
  region := Fin.elim0
  eval := fun ᵖ[x] _ w =>
    let n := UInt32.ofBitVec x
    let grant := w.grant w.history n
    let history := (⟨.allocate n, grant⟩ : Event) :: w.history
    if grant then
      if 4 * n.toNat < t.limit then
        .ok (ᵖ[1, View.vector ⟨w.heap.size⟩ n.toNat],
          {w with heap := w.heap.push (some ⟨n, true, fun _ => none⟩), history})
      else .error .indexOverflow
    else .ok (ᵖ[0, View.vector ⟨w.heap.size⟩ 0], {w with history})
  render := fun ᵖ[n] _ _ => do
    let defs := tryAllocDefs t
    unless (← get).imports.contains defs do
      modify fun st => {st with imports := defs :: st.imports}
    return "func.call @sys$try_alloc(" ++ n ++ ") : (i32) -> (i1, memref<?xi32>)"

end
end Sys
