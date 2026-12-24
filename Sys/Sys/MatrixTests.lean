module
import Sys.MatrixSIMD
import Sys.Audit
meta import Sys.MatrixSIMD

open MetaCompilation.Runtime

namespace Sys.Matrix.Tests

def buf (n : UInt32) : Option Buffer := some ⟨n, false, fun _ => some 0⟩
def one : Slice := ⟨⟨0⟩, 1⟩
def zeros : Data := fun _ _ => 0

example : ¬ Ready one one one 1 1 1 #[buf 1] .rows zeros zeros false :=
  fun bad => bad.separateA rfl

example : ¬ Input one #[buf 1] .columns 65536 65536 zeros := by
  intro bad
  have := bad.extent
  contradiction

example : ¬ Input one #[some ⟨1, false, fun _ => none⟩] .rows 1 1 zeros := by
  intro bad
  have load := bad.row (n := 1) (i := 0) (j := 0) (by decide) (by decide)
  contradiction

example : dot (fun _ _ => 4294967295) (fun _ _ => 2) 0 0 3 = 4294967290 := rfl

def args : Env [.slice, .slice, .u32, .u32, .u32, .u32] :=
  Env.push (t := .slice) (Env.push (t := .slice) (Env.push (Env.push (Env.push (Env.push Env.empty 1) 0) 2) 2)
    ⟨⟨1⟩, 4⟩) ⟨⟨0⟩, 2⟩

def heap (mid₁ mid₂ : Word) : Heap :=
  #[some ⟨2, false, fun i => some (if i = 0 then 2 else 3)⟩,
    some ⟨4, false, fun i => some (if i = 1 then mid₁ else if i = 2 then mid₂ else 5)⟩]

-- The selected column is [7, 5] in both physical layouts.
example : (inner .rows).eval Policy.unrestricted.fallback args (heap 7 11) [] =
    ([], .ok (29, heap 7 11)) := rfl

example : (inner .columns).eval Policy.unrestricted.fallback args (heap 11 7) [] =
    ([], .ok (29, heap 11 7)) := rfl

def simd := sys% (a : Slice, i : UInt32, b : Slice, j : UInt32) do
  dot4 a i b j

def adjacent := sys% (a : Slice, i : UInt32, b : Slice, j : UInt32) do
  dot4 a 0 b (j + 1)

def vectors (i j : UInt32) : Env DotArgs :=
  Env.push (t := .slice) (Env.push (Env.push (t := .slice)
    (Env.push Env.empty j) ⟨⟨1⟩, 5⟩) i) ⟨⟨0⟩, 4⟩

def memory : Heap :=
  #[some ⟨4, false, fun _ => some 2⟩, some ⟨5, false, fun i => some (BitVec.ofNat 32 i)⟩]

example : adjacent.eval Policy.unrestricted.fallback (vectors 42 0) memory [] =
    ([], .ok (20, memory)) := rfl

example : simd.eval Policy.unrestricted.fallback (vectors 0 1) memory [] =
    ([], .ok (20, memory)) := rfl
example : simd.eval Policy.unrestricted.fallback (vectors 1 0) memory [] =
    ([], .error .outOfBounds) := rfl
example : simd.eval Policy.unrestricted.fallback (vectors 0 4294967295) memory [] =
    ([], .error .outOfBounds) := rfl
example : simd.eval Policy.unrestricted.fallback (vectors 0 1)
    #[buf 4, some ⟨5, false, fun i => if i = 4 then none else some 1⟩] [] =
    ([], .error .uninitialized) := rfl
example : (simd.effect (vectors 0 1) (fun _ => .leaf []) [] 20).log =
    [⟨[], .access ⟨⟨1⟩, 1, 4, false⟩⟩, ⟨[], .access ⟨⟨0⟩, 0, 4, false⟩⟩] := rfl

end Sys.Matrix.Tests
