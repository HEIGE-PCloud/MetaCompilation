module

public import Sys.Target.MLIR.CLI.Runtime
public import Sys.Target.MLIR.Compile
public import Sys.File
public import Sys.Target.MLIR.CLI.File
public import Sys.WordLayout

/-! A bounded-space POSIX driver for a certified, resumable chunk.
The model and compiler proof cover chunk processing. As for other entry
points, native I/O and materializing the initial registers are trusted. -/

open MetaCompilation.Runtime MLIR

namespace Sys.Target.MLIR.CLI

private def constants : {a : Ty} → WordLayout a → Value a → List Nat
  | _, .integer _ _, x => [x.toNat]
  | _, .word, x => [x.toNat]
  | _, .flag, x => [if x then 1 else 0]
  | _, .unit, _ => [0]
  | _, .pair l r, (x, y) => constants l x ++ constants r y

-- Use the ordinary product ABI for state. In particular an Option is
-- passed as its tag and payload, and a unit field has an i1 register.
private def driver {a : Ty} (layout : WordLayout a) (start : Value a) (validate : Bool) : String :=
  let types := a.lower.leaves.map SSA.Ty.text
  let names := fun tag => (List.range types.length).map fun i => "%" ++ tag ++ toString i
  let init := names "init"
  let state := names "state"
  let next := names "next"
  let entries := (init.zip types).zip (constants layout start)
  let declarations := String.join (entries.map fun ((reg, ty), value) =>
    s!"    {reg} = arith.constant {value} : {ty}\n")
  let fields := SSA.csv types
  let finish := if validate then
      s!"    %accept = func.call @sys_finish({SSA.csv state}) : ({fields}) -> i1\n" ++
      "    %malformed = arith.constant 3 : i32\n" ++
      "    %status = arith.select %accept, %success, %malformed : i32\n" ++
      "    return %status : i32\n"
    else "    return %success : i32\n"
  let params := SSA.csv (state.zipWith (fun reg ty => reg ++ ": " ++ ty) types)
  r#"
  llvm.func @strlen(!llvm.ptr) -> i64
  llvm.func @read(i32, !llvm.ptr, i64) -> i64

  func.func private @sys_pump(%stdin: i32, %stdout: i32, %arg: i1, %argv: !llvm.ptr) -> i32 {
    %zero = arith.constant 0 : i64
    %z = arith.constant 0 : index
    %one = arith.constant 1 : index
    %cap = arith.constant "# ++ toString File.capacity ++ r#" : i64
    %buf = llvm.alloca %cap x i8 : (i64) -> !llvm.ptr
    %storage = memref.alloca() : memref<"# ++ toString File.capacity ++ r#"xi32>
    %base, %len = scf.if %arg -> (!llvm.ptr, i64) {
      %str = func.call @arg(%argv, %one) : (!llvm.ptr, index) -> !llvm.ptr
      %length = llvm.call @strlen(%str) : (!llvm.ptr) -> i64
      scf.yield %str, %length : !llvm.ptr, i64
    } else {
      scf.yield %buf, %zero : !llvm.ptr, i64
    }
"# ++ declarations ++
  s!"    cf.br ^read(%base, %len, {SSA.csv init} : !llvm.ptr, i64, {fields})\n" ++
  s!"  ^read(%src: !llvm.ptr, %left: i64, {params}):\n" ++ r#"
    %size, %tail, %remaining = scf.if %arg -> (i64, !llvm.ptr, i64) {
      %take = arith.minui %left, %cap : i64
      %end = llvm.getelementptr %src[%take] : (!llvm.ptr, i64) -> !llvm.ptr, i8
      %rest = arith.subi %left, %take : i64
      scf.yield %take, %end, %rest : i64, !llvm.ptr, i64
    } else {
      %got = llvm.call @read(%stdin, %buf, %cap) : (i32, !llvm.ptr, i64) -> i64
      scf.yield %got, %buf, %zero : i64, !llvm.ptr, i64
    }
    %failed = arith.cmpi slt, %size, %zero : i64
    cf.cond_br %failed, ^error, ^check
  ^check:
    %eof = arith.cmpi eq, %size, %zero : i64
    cf.cond_br %eof, ^done, ^process
  ^process:
    %n = arith.index_cast %size : i64 to index
    %words = memref.reinterpret_cast %storage to offset: [0], sizes: [%n], strides: [1]
      : memref<"# ++ toString File.capacity ++ r#"xi32> to memref<?xi32>
    scf.for %i = %z to %n step %one {
      %index = arith.index_cast %i : index to i64
      %p = llvm.getelementptr %src[%index] : (!llvm.ptr, i64) -> !llvm.ptr, i8
      %byte = llvm.load %p : !llvm.ptr -> i8
      %word = arith.extui %byte : i8 to i32
      memref.store %word, %words[%i] : memref<?xi32>
    }
"# ++
  s!"    {SSA.csv next}, %used = func.call @sys_stream(%words, {SSA.csv state})" ++
  s!" : (memref<?xi32>, {fields}) -> ({fields}, i32)\n" ++ r#"
    %count = arith.index_castui %used : i32 to index
    scf.for %j = %z to %count step %one {
      %value = memref.load %words[%j] : memref<?xi32>
      %low = arith.trunci %value : i32 to i8
      %idx = arith.index_cast %j : index to i64
      %dest = llvm.getelementptr %buf[%idx] : (!llvm.ptr, i64) -> !llvm.ptr, i8
      llvm.store %low, %dest : i8, !llvm.ptr
    }
    %bytes = arith.extui %used : i32 to i64
    cf.br ^drain(%zero : i64)
  ^drain(%pos: i64):
    %pending = arith.cmpi ult, %pos, %bytes : i64
    cf.cond_br %pending, ^write, ^advance
  ^write:
    %ptr = llvm.getelementptr %buf[%pos] : (!llvm.ptr, i64) -> !llvm.ptr, i8
    %request = arith.subi %bytes, %pos : i64
    %sent = llvm.call @write(%stdout, %ptr, %request) : (i32, !llvm.ptr, i64) -> i64
    %progress = arith.cmpi sgt, %sent, %zero : i64
    %offset = arith.addi %pos, %sent : i64
    cf.cond_br %progress, ^drain(%offset : i64), ^error
  ^advance:
"# ++
  s!"    cf.br ^read(%tail, %remaining, {SSA.csv next} : !llvm.ptr, i64, {fields})\n" ++ r#"
  ^error:
    %failure = arith.constant 1 : i32
    return %failure : i32
  ^done:
    %success = arith.constant 0 : i32
"# ++ finish ++ "  }\n"

/-- For every initialized chunk and valid state, the compiled function
returns the next state and a readable output prefix no longer than the
input. This is the interface used by the trusted read/write loop. -/
public theorem stream_refines {σ : Type} [Representation σ] (f : Stream.Step σ)
    (app : Compiled .p64 (Stream.spec f Policy.unrestricted).certify)
    (handler : Policy.unrestricted.Handler) (initial : σ) {s : Slice} {xs : List UInt32}
    {h : Heap} (valid : s.Models h xs) :
    ∃ (used : UInt32) (after : Heap) (ys : List UInt32),
      used.toNat ≤ s.size.toNat ∧ s.Models after ys ∧ ys.take used.toNat = (Stream.run f initial xs).2 ∧
      app.target.code.eval
        ᵖ[encode .p64 (a := .slice) s, encode .p64 (a := reprTy σ) (Representation.pack initial)]
        (World.ofHandler handler h []) = .ok
          (ᵖ[(encode .p64 (a := reprTy σ) (Representation.pack (Stream.run f initial xs).1),
            used.toBitVec)], World.ofHandler handler after []) := by
  let ρ : Env [.slice, reprTy σ] :=
    Env.push (t := .slice) (Env.push (t := reprTy σ) Env.empty (Representation.pack initial)) s
  obtain ⟨_, ⟨state, used⟩, after, events, _, ⟨rfl, post⟩, ok⟩ :=
    app.refines handler ρ h ⟨⟨xs, valid⟩, initial, rfl⟩ (Env.fits64 ρ)
  obtain ⟨stateEq, done⟩ := post xs initial valid rfl
  obtain ⟨bound, ys, model, prefixEq⟩ := done.output valid
  change state = _ at stateEq
  subst state
  exact ⟨used, after, ys, bound, model, prefixEq, ok⟩

/-- The file protocol may use the compiled MLIR chunk for its state
transition. The adapter widens input bytes and writes only the low bytes
of the initialized output prefix. -/
public theorem file_chunk_refines {σ : Type} [Representation σ] (f : Stream.Step σ)
    (app : Compiled .p64 (Stream.spec f Policy.unrestricted).certify)
    (handler : Policy.unrestricted.Handler) (state : σ) {s : Slice} {input : File.Bytes}
    {h : Heap} (valid : s.Models h (input.map UInt8.toUInt32)) :
    ∃ (used : UInt32) (after : Heap) (ys : List UInt32),
      used.toNat ≤ input.length ∧ s.Models after ys ∧
      (ys.take used.toNat).map UInt32.toUInt8 = (File.transform f state input).2 ∧
      app.target.code.eval
        ᵖ[encode .p64 (a := .slice) s, encode .p64 (a := reprTy σ) (Representation.pack state)]
        (World.ofHandler handler h []) = .ok
          (ᵖ[(encode .p64 (a := reprTy σ) (Representation.pack (File.transform f state input).1),
            used.toBitVec)], World.ofHandler handler after []) := by
  obtain ⟨used, after, ys, bound, initialized, written, result⟩ :=
    stream_refines f app handler state valid
  rw [valid.1, List.length_map] at bound
  exact ⟨used, after, ys, bound, initialized, congrArg (List.map UInt32.toUInt8) written, result⟩

/-- At EOF the separately compiled validator accepts exactly those states
accepted by the source model and preserves the heap and request history. -/
public theorem finish_refines {σ : Type} [Representation σ] (finish : PureFn σ Bool)
    (app : Compiled .p64 (File.finishSpec finish).certify)
    (handler : Policy.unrestricted.Handler) (state : σ) (h : Heap) :
    app.target.code.eval
      ᵖ[encode .p64 (a := reprTy σ) (Representation.pack state)]
      (World.ofHandler handler h []) =
      .ok (ᵖ[encode .p64 (a := .bool) (finish.model state)], World.ofHandler handler h []) := by
  let ρ : Env [reprTy σ] := Env.push Env.empty (Representation.pack state)
  obtain ⟨_, _, _, _, _, ⟨x, same, rfl, rfl, rfl⟩, ok⟩ :=
    app.refines handler ρ h ⟨state, rfl⟩ (Env.fits64 ρ)
  have eq : state = x := Representation.injective _ same
  subst x
  exact ok

private def standard := r#"
  func.func @main(%argc: i32, %argv: !llvm.ptr) -> i32 {
    %two = arith.constant 2 : i32
    %many = arith.cmpi ugt, %argc, %two : i32
    cf.cond_br %many, ^invalid, ^start
  ^invalid:
    func.call @reject() : () -> ()
    llvm.unreachable
  ^start:
    %stdin = arith.constant 0 : i32
    %stdout = arith.constant 1 : i32
    %arg = arith.cmpi eq, %argc, %two : i32
    %status = func.call @sys_pump(%stdin, %stdout, %arg, %argv) : (i32, i32, i1, !llvm.ptr) -> i32
    return %status : i32
  }
"#

private def streamModule {σ : Type} [Representation σ] (initial : σ) (step : Stream.Step σ)
    (layout : WordLayout (reprTy σ)) (entry : String)
    (finish : Option (PureFn σ Bool) := none) : String :=
  let compiled := compile .p64 (Stream.spec step Policy.unrestricted).certify
  let defs := match finish with
    | none => compiled.target.emitDefs "sys_stream"
    | some check =>
      let validator := compile .p64 (File.finishSpec check).certify
      compiled.target.emitPairDefs validator.target "sys_stream" "sys_finish"
  SSA.emitModule .p64 (defs ++ Runtime.common ++
    driver layout (Representation.pack initial) finish.isSome ++ entry)

/-- Compile a stateful binary filter. Only states with handle-free
representations can be kept between calls on the scratch buffer. -/
public def stream {σ : Type} [Representation σ] (initial : σ) (step : Stream.Step σ)
    (layout : WordLayout (reprTy σ) := by sys_word_layout) : String :=
  streamModule initial step layout standard

/-- Take input and output paths. Create a new output file and refuse
to replace anything already at that path. -/
public def file {σ : Type} [Representation σ] (initial : σ) (step : Stream.Step σ)
    (layout : WordLayout (reprTy σ) := by sys_word_layout) : String :=
  streamModule initial step layout Runtime.files

/-- Validate the final state at EOF. Rejection returns 3 after cleanup.
Completed output records remain available even on malformed input. -/
public def checkedFile {σ : Type} [Representation σ] (initial : σ)
    (step : Stream.Step σ) (finish : PureFn σ Bool)
    (layout : WordLayout (reprTy σ) := by sys_word_layout) : String :=
  streamModule initial step layout Runtime.files (some finish)

end Sys.Target.MLIR.CLI
