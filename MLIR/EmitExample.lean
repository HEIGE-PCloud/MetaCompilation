module

import MLIR.Sys.Examples
import MLIR.Sys.QueueNative
import MLIR.Sys.Schedule
import MLIR.Sys.VM
import MLIR.Sys.WindowExample
import MLIR.Sys.Search
import MLIR.Sys.Parity
import MLIR.Sys.VectorExample
import MLIR.Sys.Span
import MLIR.Sys.HandleExample
import MLIR.Sys.HashExample
import MLIR.Sys.BoxExample
import MLIR.Sys.ArenaExample
import MLIR.Sys.Iteration
import MLIR.Sys.ArrayExample
import MLIR.Sys.LinkExample
import MLIR.Sys.OptimizeExample
import MLIR.Sys.SpecializeExample
import MLIR.Sys.FusionExample
import MLIR.Sys.MatrixSIMD
import MLIR.Sys.ByteAccess
import MLIR.Sys.StoredExample
import MLIR.Sys.LinkedExample
import MLIR.Sys.Pool
import MLIR.Examples
import MLIR.SSA.Examples
import MLIR.Source.Examples
import MLIR.Source.Reverse

open MLIR.Examples
open MLIR.Source.Mut (compile reverse reverseTwice)

-- Native checks compare both the returned word and the modified allocation
-- against the original Sys denotation, independently of the compiler.
private def sysReference : IO String := do
  let words : List UInt32 := [0, 1, 2, 7, 255, 65535, 65536, 2147483648, 4294967295]
  let mut rows := #[]
  for old in words do
    for n in words do
      let h : MLIR.Heap := #[some ⟨1, false, fun _ => some old.toBitVec⟩]
      let env : MLIR.Sys.Env [.cell, .u32] :=
        MLIR.Sys.Env.push (t := .cell) (MLIR.Sys.Env.push (t := .u32) MLIR.Sys.Env.empty n) ⟨⟨0⟩⟩
      let run := (MLIR.Sys.Examples.increment.denote env).run MLIR.Policy.unrestricted.fallback 1 h
      let some (.ok (result, heap)) := run.2 | throw (IO.userError "increment failed")
      let .ok (newWord, _) := MLIR.Heap.load 1 ⟨0⟩ 0 heap | throw (IO.userError "cell missing")
      rows := rows.push s!"{old} {n} {result} {newWord.toNat}"
  return String.intercalate "\n" rows.toList

private def windowReference : IO String := do
  let mut rows := #[]
  for n in [2, 3, 8, 33, 257] do
    let initial : MLIR.Buffer := ⟨UInt32.ofNat n, false,
      fun i => some (UInt32.ofNat (i * 0x80000001)).toBitVec⟩
    let input : MLIR.Sys.Slice := ⟨⟨0⟩, initial.size⟩
    for i in [:n-1] do
      for delta in ([0, 1, 0xFFFFFFFF, 0x80000000] : List UInt32) do
        let env : MLIR.Sys.Env [.slice, .u32, .u32] :=
          MLIR.Sys.Env.push (MLIR.Sys.Env.push (MLIR.Sys.Env.push MLIR.Sys.Env.empty delta)
            (UInt32.ofNat i)) input
        let run := (MLIR.Sys.Windows.update.denote env).run MLIR.Policy.unrestricted.fallback 1 #[some initial]
        let some (.ok (x, after)) := run.2 | throw (IO.userError "window update failed")
        let .ok (stored, _) := input.load (UInt32.ofNat (i+1)) after | throw (IO.userError "window missing")
        rows := rows.push s!"{n} {i} {delta} {x} {stored.toNat}"
  return String.intercalate "\n" rows.toList

public def main (args : List String) : IO Unit := do
  let text ← match args with
    | [] | ["guarded"] => pure (checkedGuarded.emit "read_or_zero")
    | ["release"] => pure (checkedRelease.emit "release_then_read")
    | ["read"] => pure (checkedRead.emit "read")
    | ["add"] => pure (checkedAdd.emit "wrapping_add")
    | ["quotient"] => pure (checkedQuotient.emit "quotient")
    | ["roundTrip"] => pure (checkedRoundTrip.emit "round_trip")
    | ["sum"] => pure ((MLIR.Source.compile .p64 MLIR.Source.Examples.sum).target.emit "array_sum")
    | ["sum32"] => pure ((MLIR.Source.compile .p32 MLIR.Source.Examples.sum).target.emit "array_sum32")
    | ["foldGuarded"] =>
      pure ((MLIR.Source.compile .p64 MLIR.Source.Examples.guarded).target.emit "guarded_fold")
    | ["foldDivide"] =>
      pure ((MLIR.Source.compile .p64 MLIR.Source.Examples.divideAll).target.emit "divide_fold")
    | ["reverse"] => pure ((compile .p64 reverse).target.emit "reverse_in_place")
    | ["reverse32"] => pure ((compile .p32 reverse).target.emit "reverse_in_place32")
    | ["reverseTwice"] => pure ((compile .p64 reverseTwice).target.emit "reverse_twice")
    | ["memcpy"] => pure ((MLIR.Source.Bytes.compile .p64 MLIR.Source.Bytes.copy).target.emit "copy_bytes")
    | ["memcpy32"] => pure ((MLIR.Source.Bytes.compile .p32 MLIR.Source.Bytes.copy).target.emit "copy_bytes32")
    | ["memmove"] => pure ((MLIR.Source.Bytes.compile .p64 MLIR.Source.Bytes.move).target.emit "move_bytes")
    | ["memmove32"] => pure ((MLIR.Source.Bytes.compile .p32 MLIR.Source.Bytes.move).target.emit "move_bytes32")
    | ["sysReference"] => sysReference
    | ["sysIncrement"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Examples.checkedIncrement).target.emit "sys_increment")
    | ["sysIncrement32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Examples.checkedIncrement).target.emit "sys_increment32")
    | ["sysSquare"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Examples.checkedRoundTrip).target.emit "sys_square")
    | ["sysWindowReference"] => windowReference
    | ["sysWindowSum"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Windows.sumSpec.certify).target.emit "sys_window_sum")
    | ["sysWindowSum32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Windows.sumSpec.certify).target.emit "sys_window_sum32")
    | ["sysWindow"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Windows.update_checked.certify).target.emit "sys_window")
    | ["sysWindow32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Windows.update_checked.certify).target.emit "sys_window32")
    | ["sysPool"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Pool.exercise.certify).target.emit "sys_pool")
    | ["sysPool32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Pool.exercise.certify).target.emit "sys_pool32")
    | ["sysList"] =>
      pure ((MLIR.Sys.compile .p64 (MLIR.Sys.Linked.runSpec .p64).certify).target.emit "sys_list")
    | ["sysList32"] =>
      pure ((MLIR.Sys.compile .p32 (MLIR.Sys.Linked.runSpec .p32).certify).target.emit "sys_list32")
    | ["sysListReverse"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Linked.reverseChecked.certify).target.emit "sys_list_reverse")
    | ["sysListReverse32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Linked.reverseChecked.certify).target.emit "sys_list_reverse32")
    | ["sysLookup"] => pure ((MLIR.Sys.VM.compiled .p64).target.emit "sys_lookup")
    | ["sysLookup32"] => pure ((MLIR.Sys.VM.compiled .p32).target.emit "sys_lookup32")
    | ["schedule", target, loadAxes, storeAxes] => do
      let some kernel := MLIR.Sys.GPU.Search.check loadAxes storeAxes
        | throw (IO.userError "each lane order must be a permutation of x and y")
      match target with
      | "serial" => pure (kernel.emit .serial)
      | "device" => pure (kernel.emit .device)
      | _ => throw (IO.userError "expected serial or device")
    | ["gpuTranspose"] => pure (MLIR.Sys.GPU.transposeKernel.emit .device)
    | ["sysTransposeScalar"] =>
      pure ((MLIR.Sys.GPU.compiled .p64).target.emit "sys_transpose_scalar")
    | ["sysTranspose"] => pure (MLIR.Sys.GPU.transposeKernel.emit .serial)
    | ["sysQueuePush"] =>
      pure ((MLIR.Sys.Queue.pushCompiled .p64).target.emit "sys_queue_push")
    | ["sysQueuePush32"] =>
      pure ((MLIR.Sys.Queue.pushCompiled .p32).target.emit "sys_queue_push32")
    | ["sysQueuePop"] =>
      pure ((MLIR.Sys.Queue.popCompiled .p64).target.emit "sys_queue_pop")
    | ["sysQueuePop32"] =>
      pure ((MLIR.Sys.Queue.popCompiled .p32).target.emit "sys_queue_pop32")
    | ["sysQueueAdvance"] =>
      pure ((MLIR.Sys.Queue.advanceCompiled .p64).target.emit "sys_queue_advance")
    | ["sysQueueAdvance32"] =>
      pure ((MLIR.Sys.Queue.advanceCompiled .p32).target.emit "sys_queue_advance32")
    | ["sysMatrixVector"] =>
      pure ((MLIR.Sys.Matrix.vectorized.compiled .p64).target.emit "sys_matrix_vector")
    | ["sysMatrixVector32"] =>
      pure ((MLIR.Sys.Matrix.vectorized.compiled .p32).target.emit "sys_matrix_vector32")
    | ["sysStored"] =>
      pure ((MLIR.Sys.StoredExample.compiled .p64).target.emit "sys_stored")
    | ["sysStored32"] =>
      pure ((MLIR.Sys.StoredExample.compiled .p32).target.emit "sys_stored32")
    | ["sysByteLE"] =>
      pure ((MLIR.Sys.ByteAccess.compiled .little .p64).target.emit "sys_byte_le")
    | ["sysByteLE32"] =>
      pure ((MLIR.Sys.ByteAccess.compiled .little .p32).target.emit "sys_byte_le32")
    | ["sysByteBE"] =>
      pure ((MLIR.Sys.ByteAccess.compiled .big .p64).target.emit "sys_byte_be")
    | ["sysByteBE32"] =>
      pure ((MLIR.Sys.ByteAccess.compiled .big .p32).target.emit "sys_byte_be32")
    | ["sysMatrix"] =>
      pure ((MLIR.Sys.Matrix.compiled .rows .p64).target.emit "sys_matrix")
    | ["sysMatrix32"] =>
      pure ((MLIR.Sys.Matrix.compiled .rows .p32).target.emit "sys_matrix32")
    | ["sysMatrixColumns"] =>
      pure ((MLIR.Sys.Matrix.compiled .columns .p64).target.emit "sys_matrix_columns")
    | ["sysMatrixColumns32"] =>
      pure ((MLIR.Sys.Matrix.compiled .columns .p32).target.emit "sys_matrix_columns32")
    | ["sysSeparate"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Moments.spec.certify).target.emit "sys_separate")
    | ["sysSeparate32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Moments.spec.certify).target.emit "sys_separate32")
    | ["sysFused"] =>
      pure ((MLIR.Sys.Moments.compiled .p64).target.emit "sys_fused")
    | ["sysFused32"] =>
      pure ((MLIR.Sys.Moments.compiled .p32).target.emit "sys_fused32")
    | ["sysScratch"] =>
      pure ((MLIR.Sys.Scratch.compiled .p64).target.emit "sys_scratch")
    | ["sysScratch32"] =>
      pure ((MLIR.Sys.Scratch.compiled .p32).target.emit "sys_scratch32")
    | ["sysBaseline"] =>
      pure ((MLIR.Sys.OptimizeExample.baseline .p64).target.emit "sys_baseline")
    | ["sysBaseline32"] =>
      pure ((MLIR.Sys.OptimizeExample.baseline .p32).target.emit "sys_baseline32")
    | ["sysOptimized"] =>
      pure ((MLIR.Sys.OptimizeExample.optimized .p64).target.emit "sys_optimized")
    | ["sysOptimized32"] =>
      pure ((MLIR.Sys.OptimizeExample.optimized .p32).target.emit "sys_optimized32")
    | ["sysForeign"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.LinkExample.spec.certify).target.emit "sys_foreign")
    | ["sysForeign32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.LinkExample.spec.certify).target.emit "sys_foreign32")
    | ["sysTable"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Tables.exampleSpec.certify).target.emit "sys_table")
    | ["sysTable32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Tables.exampleSpec.certify).target.emit "sys_table32")
    | ["sysMean"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Iteration.meanSpec.certify).target.emit "sys_mean")
    | ["sysMean32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Iteration.meanSpec.certify).target.emit "sys_mean32")
    | ["sysArena"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Arena.exampleSpec.certify).target.emit "sys_arena")
    | ["sysArena32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Arena.exampleSpec.certify).target.emit "sys_arena32")
    | ["sysBox"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Box.exampleSpec.certify).target.emit "sys_box")
    | ["sysBox32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Box.exampleSpec.certify).target.emit "sys_box32")
    | ["sysHash"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Hash.spec.certify).target.emit "sys_hash")
    | ["sysHash32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Hash.spec.certify).target.emit "sys_hash32")
    | ["sysHandle"] =>
      pure ((MLIR.Sys.compile .p64 (MLIR.Sys.Vec.Handle.exampleSpec .p64).certify).target.emit "sys_handle")
    | ["sysHandle32"] =>
      pure ((MLIR.Sys.compile .p32 (MLIR.Sys.Vec.Handle.exampleSpec .p32).certify).target.emit "sys_handle32")
    | ["sysSpan"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Span.exampleSpec.certify).target.emit "sys_span")
    | ["sysSpan32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Span.exampleSpec.certify).target.emit "sys_span32")
    | ["sysVec"] =>
      pure ((MLIR.Sys.compile .p64 (MLIR.Sys.Vec.exampleSpec .p64).certify).target.emit "sys_vec")
    | ["sysVec32"] =>
      pure ((MLIR.Sys.compile .p32 (MLIR.Sys.Vec.exampleSpec .p32).certify).target.emit "sys_vec32")
    | ["sysParity"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Sep.paritySpec.certify).target.emit "sys_parity")
    | ["sysParity32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Sep.paritySpec.certify).target.emit "sys_parity32")
    | ["sysSearch"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Search.spec.certify).target.emit "sys_search")
    | ["sysSearch32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Search.spec.certify).target.emit "sys_search32")
    | ["sysSum"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Examples.sumSpec.certify).target.emit "sys_sum")
    | ["sysSum32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Examples.sumSpec.certify).target.emit "sys_sum32")
    | ["sysExchange"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Examples.exchangeSpec.certify).target.emit "sys_exchange")
    | ["sysExchange32"] =>
      pure ((MLIR.Sys.compile .p32 MLIR.Sys.Examples.exchangeSpec.certify).target.emit "sys_exchange32")
    | ["sysTwice"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Examples.twiceSpec.certify).target.emit "sys_twice")
    | ["sysBounded"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Examples.boundedQuotient).target.emit "sys_bounded")
    | ["sysDivide"] =>
      pure ((MLIR.Sys.compile .p64 MLIR.Sys.Examples.quotient).target.emit "sys_divide")
    | ["weighted"] => pure (MLIR.SSA.Examples.checkedWeighted.emit "weighted")
    | ["read2d"] => pure (MLIR.SSA.Examples.checkedRead2D.emit "read2d")
    | ["popcount"] => pure (MLIR.SSA.Examples.count.emit "popcount")
    | _ => throw (IO.userError ("usage: mlirExample [guarded|read|add|quotient|roundTrip|release|" ++
      "sum|sum32|foldGuarded|foldDivide|reverse|reverse32|reverseTwice|" ++
      "memcpy|memcpy32|memmove|memmove32|weighted|read2d|popcount|" ++
      "sysIncrement|sysIncrement32|sysSquare|sysDivide|sysTwice|sysBounded|" ++
      "sysExchange|sysExchange32|sysSum|sysSum32|sysSearch|sysSearch32|" ++
      "schedule <serial|device> <xy|yx> <xy|yx>|sysLookup|sysLookup32|gpuTranspose|sysTranspose|sysTransposeScalar|sysQueuePush|sysQueuePush32|sysQueuePop|sysQueuePop32|sysQueueAdvance|sysQueueAdvance32|" ++
      "sysParity|sysParity32|sysStored|sysStored32|sysByteLE|sysByteLE32|sysByteBE|sysByteBE32|sysMatrix|sysMatrix32|sysMatrixColumns|sysMatrixColumns32|sysMatrixVector|sysMatrixVector32|sysSeparate|sysSeparate32|sysFused|sysFused32|sysScratch|sysScratch32|sysBaseline|sysBaseline32|sysOptimized|sysOptimized32|sysForeign|sysForeign32|sysTable|sysTable32|sysMean|sysMean32|sysArena|sysArena32|sysBox|sysBox32|sysHash|sysHash32|sysHandle|sysHandle32|sysSpan|sysSpan32|sysVec|sysVec32|sysList|sysList32|" ++
      "sysPool|sysPool32|sysListReverse|sysListReverse32|sysWindow|sysWindow32|" ++
      "sysWindowSum|sysWindowSum32|sysWindowReference|sysReference]"))
  IO.print text
