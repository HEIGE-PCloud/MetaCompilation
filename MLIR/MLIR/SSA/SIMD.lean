module
public import MLIR.SSA.MemRef
public import MLIR.SSA.Arith
public import MLIR.SSA.Func

open MetaCompilation.Runtime

namespace MLIR.SSA.SIMD
open Var
@[expose] public section

/-- MLIR 21 converts vector loads with host-sized descriptor indices.
For 32-bit descriptors, assemble the vector from four scalar loads. -/
def load32 (base i pad : String) : Print String := do
  let one ← fresh
  let j ← fresh
  let k ← fresh
  let l ← fresh
  let x ← fresh
  let y ← fresh
  let z ← fresh
  let w ← fresh
  let v ← fresh
  let lines := [
    s!"{one} = arith.constant 1 : index",
    s!"{j} = arith.addi {i}, {one} : index",
    s!"{k} = arith.addi {j}, {one} : index",
    s!"{l} = arith.addi {k}, {one} : index",
    s!"{x} = memref.load {base}[{i}] : memref<?xi32>",
    s!"{y} = memref.load {base}[{j}] : memref<?xi32>",
    s!"{z} = memref.load {base}[{k}] : memref<?xi32>",
    s!"{w} = memref.load {base}[{l}] : memref<?xi32>",
    s!"{v} = vector.from_elements {x}, {y}, {z}, {w} : vector<4xi32>",
    s!"scf.yield {v} : vector<4xi32>"]
  return "scf.execute_region -> vector<4xi32> {\n" ++
    String.join (lines.map (pad ++ "  " ++ · ++ "\n")) ++ pad ++ "}"

def load : Op t [MemRef.vector, .index] [.vec4] where
  region := Fin.elim0
  eval := fun ᵖ[s, i] _ h => do
    let ⟨base, [size], 0, []⟩ := s | throw .invalidLayout
    if size ≥ UInt32.size ∨ 4 * size ≥ t.limit then throw .indexOverflow
    let q ← Quad.load (UInt32.ofNat size) base i.toNat h
    return (ᵖ[q], h)
  render := fun ᵖ[s, i] _ pad =>
    match t with
    | .p64 => pure s!"vector.load {s}[{i}] : memref<?xi32>, vector<4xi32>"
    | .p32 => load32 s i pad

def mul : Op t [.vec4, .vec4] [.vec4] :=
  .simple (fun ᵖ[x, y] h => .ok (ᵖ[x.mul y], h))
    fun xs => "arith.muli " ++ operands xs ++ " : vector<4xi32>"

def reduce : Op t [.vec4] [word] :=
  .simple (fun ᵖ[x] h => .ok (ᵖ[x.sum.toBitVec], h))
    fun xs => "vector.reduction <add>, " ++ operands xs ++ " : vector<4xi32> into i32"

abbrev inputs := [MemRef.vector, word, MemRef.vector, word]

def dot : Func t inputs [word] :=
  .single <|
    .letE Arith.toIndex ᵖ[there here] <|
    .letE load ᵖ[there here, here] <|
    .letE Arith.toIndex ᵖ[there (there (there (there (there here))))] <|
    .letE load ᵖ[there (there (there (there (there here)))), here] <|
    .letE mul ᵖ[there (there here), here] <|
    .letE reduce ᵖ[here] <|
    .ret ᵖ[here]

end
end MLIR.SSA.SIMD
