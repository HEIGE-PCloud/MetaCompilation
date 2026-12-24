module

import Sys.Target.MLIR.Examples
import Sys.Target.MLIR.GPUEmit
import Sys.Examples
import Sys.QueueNative
import Sys.Schedule
import Sys.VM
import Sys.WindowExample
import Sys.Search
import Sys.Parity
import Sys.VectorExample
import Sys.Span
import Sys.HandleExample
import Sys.HashExample
import Sys.BoxExample
import Sys.ArenaExample
import Sys.Iteration
import Sys.ArrayExample
import Sys.LinkExample
import Sys.OptimizeExample
import Sys.SpecializeExample
import Sys.FusionExample
import Sys.MatrixSIMD
import Sys.ByteAccess
import Sys.StoredExample
import Sys.LinkedExample
import Sys.Pool

open MetaCompilation.Runtime

-- Native checks compare both the returned word and the modified allocation
-- against the original Sys denotation, independently of the compiler.
private def sysReference : IO String := do
  let words : List UInt32 := [0, 1, 2, 7, 255, 65535, 65536, 2147483648, 4294967295]
  let mut rows := #[]
  for old in words do
    for n in words do
      let h : Heap := #[some ⟨1, false, fun _ => some old.toBitVec⟩]
      let env : Sys.Env [.cell, .u32] :=
        Sys.Env.push (t := .cell) (Sys.Env.push (t := .u32) Sys.Env.empty n) ⟨⟨0⟩⟩
      let run := (Sys.Examples.increment.denote env).run Policy.unrestricted.fallback 1 h
      let some (.ok (result, heap)) := run.2 | throw (IO.userError "increment failed")
      let .ok (newWord, _) := Heap.load 1 ⟨0⟩ 0 heap | throw (IO.userError "cell missing")
      rows := rows.push s!"{old} {n} {result} {newWord.toNat}"
  return String.intercalate "\n" rows.toList

private def windowReference : IO String := do
  let mut rows := #[]
  for n in [2, 3, 8, 33, 257] do
    let initial : Buffer := ⟨UInt32.ofNat n, false,
      fun i => some (UInt32.ofNat (i * 0x80000001)).toBitVec⟩
    let input : Sys.Slice := ⟨⟨0⟩, initial.size⟩
    for i in [:n-1] do
      for delta in ([0, 1, 0xFFFFFFFF, 0x80000000] : List UInt32) do
        let env : Sys.Env [.slice, .u32, .u32] :=
          Sys.Env.push (Sys.Env.push (Sys.Env.push Sys.Env.empty delta)
            (UInt32.ofNat i)) input
        let run := (Sys.Windows.update.denote env).run Policy.unrestricted.fallback 1 #[some initial]
        let some (.ok (x, after)) := run.2 | throw (IO.userError "window update failed")
        let .ok (stored, _) := input.load (UInt32.ofNat (i+1)) after | throw (IO.userError "window missing")
        rows := rows.push s!"{n} {i} {delta} {x} {stored.toNat}"
  return String.intercalate "\n" rows.toList

public def main (args : List String) : IO Unit := do
  let text ← match args with
    | ["sysIntDiv", kind] =>
      let kinds : List Sys.IntKind := [.u8, .u16, .u64, .i8, .i16, .i32, .i64]
      let some k := kinds.find? fun k => kind == (if k.signed then "i" else "u") ++ toString k.bits
        | throw (IO.userError "expected u8, u16, u64, i8, i16, i32 or i64")
      let build := fun rem => (Sys.Target.MLIR.compile .p64 (Sys.Examples.divisionSpec k rem).certify).target
      pure (MLIR.SSA.emitModule .p64 ((build false).emitDefs "sys_quotient" ++
        (build true).emitDefs "sys_remainder"))
    | ["sysReference"] => sysReference
    | ["sysProbe"] =>
      pure ((Sys.Target.MLIR.compile .p64 (Sys.Examples.probeSpec (Sys.fallibleAllocator .p64)).certify).target.emit
        "sys_probe")
    | ["sysProbe32"] =>
      pure ((Sys.Target.MLIR.compile .p32 (Sys.Examples.probeSpec (Sys.fallibleAllocator .p32)).certify).target.emit
        "sys_probe32")
    | ["sysIncrement"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Examples.checkedIncrement).target.emit "sys_increment")
    | ["sysIncrement32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Examples.checkedIncrement).target.emit "sys_increment32")
    | ["sysSquare"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Examples.checkedRoundTrip).target.emit "sys_square")
    | ["sysWindowReference"] => windowReference
    | ["sysWindowSum"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Windows.sumSpec.certify).target.emit "sys_window_sum")
    | ["sysWindowSum32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Windows.sumSpec.certify).target.emit "sys_window_sum32")
    | ["sysWindow"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Windows.update_checked.certify).target.emit "sys_window")
    | ["sysWindow32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Windows.update_checked.certify).target.emit "sys_window32")
    | ["sysPool"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Pool.exercise.certify).target.emit "sys_pool")
    | ["sysPool32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Pool.exercise.certify).target.emit "sys_pool32")
    | ["sysList"] =>
      pure ((Sys.Target.MLIR.compile .p64 (Sys.Linked.runSpec .p64).certify).target.emit "sys_list")
    | ["sysList32"] =>
      pure ((Sys.Target.MLIR.compile .p32 (Sys.Linked.runSpec .p32).certify).target.emit "sys_list32")
    | ["sysListReverse"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Linked.reverseChecked.certify).target.emit "sys_list_reverse")
    | ["sysListReverse32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Linked.reverseChecked.certify).target.emit "sys_list_reverse32")
    | ["sysLookup"] => pure ((Sys.VM.compiled .p64).target.emit "sys_lookup")
    | ["sysLookup32"] => pure ((Sys.VM.compiled .p32).target.emit "sys_lookup32")
    | ["schedule", target, loadAxes, storeAxes] => do
      let some kernel := Sys.GPU.Search.check loadAxes storeAxes
        | throw (IO.userError "each lane order must be a permutation of x and y")
      match target with
      | "serial" => pure (kernel.emit .serial)
      | "device" => pure (kernel.emit .device)
      | _ => throw (IO.userError "expected serial or device")
    | ["gpuTranspose"] => pure (Sys.GPU.transposeKernel.emit .device)
    | ["sysTransposeScalar"] =>
      pure ((Sys.GPU.compiled .p64).target.emit "sys_transpose_scalar")
    | ["sysTranspose"] => pure (Sys.GPU.transposeKernel.emit .serial)
    | ["sysQueuePush"] =>
      pure ((Sys.Queue.pushCompiled .p64).target.emit "sys_queue_push")
    | ["sysQueuePush32"] =>
      pure ((Sys.Queue.pushCompiled .p32).target.emit "sys_queue_push32")
    | ["sysQueuePop"] =>
      pure ((Sys.Queue.popCompiled .p64).target.emit "sys_queue_pop")
    | ["sysQueuePop32"] =>
      pure ((Sys.Queue.popCompiled .p32).target.emit "sys_queue_pop32")
    | ["sysQueueAdvance"] =>
      pure ((Sys.Queue.advanceCompiled .p64).target.emit "sys_queue_advance")
    | ["sysQueueAdvance32"] =>
      pure ((Sys.Queue.advanceCompiled .p32).target.emit "sys_queue_advance32")
    | ["sysMatrixVector"] =>
      pure ((Sys.Matrix.vectorized.compiled .p64).target.emit "sys_matrix_vector")
    | ["sysMatrixVector32"] =>
      pure ((Sys.Matrix.vectorized.compiled .p32).target.emit "sys_matrix_vector32")
    | ["sysSampleWrite"] =>
      pure ((Sys.StoredExample.writeCompiled .p64).target.emit "sys_sample_write")
    | ["sysSampleWrite32"] =>
      pure ((Sys.StoredExample.writeCompiled .p32).target.emit "sys_sample_write32")
    | ["sysSampleRead"] =>
      pure ((Sys.StoredExample.readCompiled .p64).target.emit "sys_sample_read")
    | ["sysSampleRead32"] =>
      pure ((Sys.StoredExample.readCompiled .p32).target.emit "sys_sample_read32")
    | ["sysStored"] =>
      pure ((Sys.StoredExample.compiled .p64).target.emit "sys_stored")
    | ["sysStored32"] =>
      pure ((Sys.StoredExample.compiled .p32).target.emit "sys_stored32")
    | ["sysByteLE"] =>
      pure ((Sys.ByteAccess.compiled .little .p64).target.emit "sys_byte_le")
    | ["sysByteLE32"] =>
      pure ((Sys.ByteAccess.compiled .little .p32).target.emit "sys_byte_le32")
    | ["sysByteBE"] =>
      pure ((Sys.ByteAccess.compiled .big .p64).target.emit "sys_byte_be")
    | ["sysByteBE32"] =>
      pure ((Sys.ByteAccess.compiled .big .p32).target.emit "sys_byte_be32")
    | ["sysMatrix"] =>
      pure ((Sys.Matrix.compiled .rows .p64).target.emit "sys_matrix")
    | ["sysMatrix32"] =>
      pure ((Sys.Matrix.compiled .rows .p32).target.emit "sys_matrix32")
    | ["sysMatrixColumns"] =>
      pure ((Sys.Matrix.compiled .columns .p64).target.emit "sys_matrix_columns")
    | ["sysMatrixColumns32"] =>
      pure ((Sys.Matrix.compiled .columns .p32).target.emit "sys_matrix_columns32")
    | ["sysSeparate"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Moments.spec.certify).target.emit "sys_separate")
    | ["sysSeparate32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Moments.spec.certify).target.emit "sys_separate32")
    | ["sysFused"] =>
      pure ((Sys.Moments.compiled .p64).target.emit "sys_fused")
    | ["sysFused32"] =>
      pure ((Sys.Moments.compiled .p32).target.emit "sys_fused32")
    | ["sysScratch"] =>
      pure ((Sys.Scratch.compiled .p64).target.emit "sys_scratch")
    | ["sysScratch32"] =>
      pure ((Sys.Scratch.compiled .p32).target.emit "sys_scratch32")
    | ["sysBaseline"] =>
      pure ((Sys.OptimizeExample.baseline .p64).target.emit "sys_baseline")
    | ["sysBaseline32"] =>
      pure ((Sys.OptimizeExample.baseline .p32).target.emit "sys_baseline32")
    | ["sysOptimized"] =>
      pure ((Sys.OptimizeExample.optimized .p64).target.emit "sys_optimized")
    | ["sysOptimized32"] =>
      pure ((Sys.OptimizeExample.optimized .p32).target.emit "sys_optimized32")
    | ["sysForeign"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.LinkExample.spec.certify).target.emit "sys_foreign")
    | ["sysForeign32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.LinkExample.spec.certify).target.emit "sys_foreign32")
    | ["sysTable"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Tables.exampleSpec.certify).target.emit "sys_table")
    | ["sysTable32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Tables.exampleSpec.certify).target.emit "sys_table32")
    | ["sysMean"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Iteration.meanSpec.certify).target.emit "sys_mean")
    | ["sysMean32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Iteration.meanSpec.certify).target.emit "sys_mean32")
    | ["sysArena"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Arena.exampleSpec.certify).target.emit "sys_arena")
    | ["sysArena32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Arena.exampleSpec.certify).target.emit "sys_arena32")
    | ["sysBox"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Box.exampleSpec.certify).target.emit "sys_box")
    | ["sysBox32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Box.exampleSpec.certify).target.emit "sys_box32")
    | ["sysHash"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Hash.spec.certify).target.emit "sys_hash")
    | ["sysHash32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Hash.spec.certify).target.emit "sys_hash32")
    | ["sysHandle"] =>
      pure ((Sys.Target.MLIR.compile .p64 (Sys.Vec.Handle.exampleSpec .p64).certify).target.emit "sys_handle")
    | ["sysHandle32"] =>
      pure ((Sys.Target.MLIR.compile .p32 (Sys.Vec.Handle.exampleSpec .p32).certify).target.emit "sys_handle32")
    | ["sysSpan"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Span.exampleSpec.certify).target.emit "sys_span")
    | ["sysSpan32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Span.exampleSpec.certify).target.emit "sys_span32")
    | ["sysVec"] =>
      pure ((Sys.Target.MLIR.compile .p64 (Sys.Vec.exampleSpec .p64).certify).target.emit "sys_vec")
    | ["sysVec32"] =>
      pure ((Sys.Target.MLIR.compile .p32 (Sys.Vec.exampleSpec .p32).certify).target.emit "sys_vec32")
    | ["sysParity"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Sep.paritySpec.certify).target.emit "sys_parity")
    | ["sysParity32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Sep.paritySpec.certify).target.emit "sys_parity32")
    | ["sysSearch"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Search.spec.certify).target.emit "sys_search")
    | ["sysSearch32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Search.spec.certify).target.emit "sys_search32")
    | ["sysSum"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Examples.sumSpec.certify).target.emit "sys_sum")
    | ["sysSum32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Examples.sumSpec.certify).target.emit "sys_sum32")
    | ["sysExchange"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Examples.exchangeSpec.certify).target.emit "sys_exchange")
    | ["sysExchange32"] =>
      pure ((Sys.Target.MLIR.compile .p32 Sys.Examples.exchangeSpec.certify).target.emit "sys_exchange32")
    | ["sysTwice"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Examples.twiceSpec.certify).target.emit "sys_twice")
    | ["sysBounded"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Examples.boundedQuotient).target.emit "sys_bounded")
    | ["sysDivide"] =>
      pure ((Sys.Target.MLIR.compile .p64 Sys.Examples.quotient).target.emit "sys_divide")
    | _ => throw (IO.userError ("usage: sysExample [" ++
      "sysIncrement|sysIncrement32|sysSquare|sysDivide|sysTwice|sysBounded|" ++
      "sysExchange|sysExchange32|sysSum|sysSum32|sysSearch|sysSearch32|" ++
      "schedule <serial|device> <xy|yx> <xy|yx>|sysLookup|sysLookup32|gpuTranspose|sysTranspose|sysTransposeScalar|sysQueuePush|sysQueuePush32|sysQueuePop|sysQueuePop32|sysQueueAdvance|sysQueueAdvance32|" ++
      "sysIntDiv KIND|sysParity|sysParity32|sysStored|sysStored32|sysSampleWrite|sysSampleWrite32|sysSampleRead|sysSampleRead32|sysByteLE|sysByteLE32|sysByteBE|sysByteBE32|sysMatrix|sysMatrix32|sysMatrixColumns|sysMatrixColumns32|sysMatrixVector|sysMatrixVector32|sysSeparate|sysSeparate32|sysFused|sysFused32|sysScratch|sysScratch32|sysBaseline|sysBaseline32|sysOptimized|sysOptimized32|sysForeign|sysForeign32|sysTable|sysTable32|sysMean|sysMean32|sysArena|sysArena32|sysBox|sysBox32|sysHash|sysHash32|sysHandle|sysHandle32|sysSpan|sysSpan32|sysVec|sysVec32|sysList|sysList32|" ++
      "sysPool|sysPool32|sysListReverse|sysListReverse32|sysWindow|sysWindow32|" ++
      "sysWindowSum|sysWindowSum32|sysWindowReference|sysReference]"))
  IO.print text
