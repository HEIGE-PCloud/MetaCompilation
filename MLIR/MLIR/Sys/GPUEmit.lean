module

public import MLIR.Sys.GPU

/-! Render the same checked two-pass tile to GPU workgroups and to a
serial CPU schedule for hosts without a compatible GPU. -/
namespace MLIR.Sys.GPU
@[expose] public section

inductive Schedule where
  | device
  | serial

def Axis.render : Axis → String
  | .x => "%x"
  | .y => "%y"

def Schedule.tileType : Schedule → String
  | .device => "memref<256xi32, #gpu.address_space<workgroup>>"
  | .serial => "memref<256xi32>"

inductive Pass where
  | load
  | store

def Tile.pass (tile : Tile) (schedule : Schedule) (phase : Pass) : String :=
  let a := match phase with
    | .load => tile.load
    | .store => tile.store
  let id := match phase with | .load => "L" | .store => "S"
  let (major, stride, minor, read, write) := match phase with
    | .load => (s!"%row{id}", "%cols", s!"%col{id}", s!"%src[%global{id}] : memref<?xi32>",
        s!"%shared[%slot{id}] : " ++ schedule.tileType)
    | .store => (s!"%col{id}", "%rows", s!"%row{id}", s!"%shared[%slot{id}] : " ++ schedule.tileType,
        s!"%dst[%global{id}] : memref<?xi32>")
  let code := String.intercalate "\n" [
    s!"%row{id} = arith.addi %baseRow, {a.rowLane.render} : index",
    s!"%col{id} = arith.addi %baseCol, {a.colLane.render} : index",
    s!"%inRow{id} = arith.cmpi ult, %row{id}, %rows : index",
    s!"%inCol{id} = arith.cmpi ult, %col{id}, %cols : index",
    s!"%live{id} = arith.andi %inRow{id}, %inCol{id} : i1",
    s!"scf.if %live{id} " ++ "{",
    s!"  %line{id} = arith.muli {major}, {stride} : index",
    s!"  %global{id} = arith.addi %line{id}, {minor} : index",
    s!"  %localRow{id} = arith.muli {a.rowLane.render}, %side : index",
    s!"  %slot{id} = arith.addi %localRow{id}, {a.colLane.render} : index",
    s!"  %word{id} = memref.load {read}",
    s!"  memref.store %word{id}, {write}",
    "}", ""]
  match schedule with
  | .device =>
    code
  | .serial =>
    "scf.for %y = %zero to %side step %one {\nscf.for %x = %zero to %side step %one {\n" ++
      code ++ "}\n}\n"

def Tile.render (t : Tile) (schedule : Schedule) : String :=
  let base := "%baseRow = arith.muli %by, %side : index\n%baseCol = arith.muli %bx, %side : index\n"
  let first := t.pass schedule .load
  let second := t.pass schedule .store
  match schedule with
  | .device => r#"module {
  gpu.module @tiles {
    gpu.func @transpose(%src: memref<?xi32>, %dst: memref<?xi32>, %rows: index, %cols: index)
        workgroup(%shared: memref<256xi32, #gpu.address_space<workgroup>>) kernel
        attributes {known_block_size = array<i32: 16, 16, 1>} {
    %side = arith.constant 16 : index
    %bx = gpu.block_id x
    %by = gpu.block_id y
    %x = gpu.thread_id x
    %y = gpu.thread_id y
"# ++ base ++ first ++ "gpu.barrier\n" ++ second ++ "gpu.return\n  }\n }\n}\n"
  | .serial => r#"module {
  func.func @sys_transpose(%src: memref<?xi32>, %dst: memref<?xi32>, %rows: index, %cols: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %side = arith.constant 16 : index
    %gridY = arith.ceildivui %rows, %side : index
    %gridX = arith.ceildivui %cols, %side : index
    %shared = memref.alloca() : memref<256xi32>
    scf.for %by = %zero to %gridY step %one {
      scf.for %bx = %zero to %gridX step %one {
"# ++ base ++ first ++ second ++ "}\n}\nreturn\n  }\n}\n"

structure Kernel where
  tile : Tile
  safe : Safe tile

def transposeKernel : Kernel := ⟨transpose, transpose_safe⟩

def Kernel.emit (k : Kernel) (s : Schedule) := k.tile.render s

end
end MLIR.Sys.GPU
