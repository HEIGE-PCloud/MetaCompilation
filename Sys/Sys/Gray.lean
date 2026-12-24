module
public import Sys.Binary

/-! Convert raw little-endian 16-bit grayscale samples to 8 bits, rounding
to the nearest level. The parser carries a single pending byte. -/
open MetaCompilation.Runtime
namespace Sys.Gray
@[expose] public section

def reduce : PureFn UInt16 UInt8 where
  program := sys% (sample : UInt16) do
    let rounded := intCast UInt32 sample + 128
    let level ← checkedDiv rounded 257
    return intCast UInt8 level
  model := fun x => UInt8.ofNat ((x.toNat + 128) / 257)
  correct := by
    intro x ρ h hist p arg
    sys_wp
    rw [arg]
    apply BitVec.eq_of_toNat_eq
    change (((x.toUInt32 + 128) / 257).toUInt8).toNat = (UInt8.ofNat ((x.toNat + 128) / 257)).toNat
    simp [UInt32.toNat_add]
    have := x.toNat_lt
    omega

theorem reduce_exact (x : UInt16) :
    (reduce.model x).toNat = (x.toNat + 128) / 257 := by
  simp [reduce]
  have := x.toNat_lt
  omega

/-- Every reconstructed level is within half a quantization step. -/
theorem nearest (x : UInt16) :
    let level := (reduce.model x).toNat * 257
    level ≤ x.toNat + 128 ∧ x.toNat ≤ level + 128 := by
  simp only [reduce_exact]
  omega

def pixel := Binary.littleEndian.andThen reduce
def step := Binary.pairs pixel

theorem pixel_exact (lo hi : UInt8) :
    (pixel.model (lo, hi)).toNat = (lo.toNat + hi.toNat * 256 + 128) / 257 := by
  change (reduce.model (Binary.littleEndian.model (lo, hi))).toNat = _
  rw [reduce_exact, Binary.littleEndian_exact]

theorem accepted (input : File.Bytes) :
    Binary.complete.model (File.transform step none input).1 = true ↔
      ∃ xs, input = Binary.bytes xs :=
  Binary.valid_iff pixel input

theorem convert (xs : List Binary.Pair) :
    File.transform step none (Binary.bytes xs) =
      (none, xs.map fun p => UInt8.ofNat ((p.1.toNat + p.2.toNat * 256 + 128) / 257)) := by
  rw [step, Binary.transform_pairs]
  congr 2
  funext p
  cases p
  simp [pixel, PureFn.andThen, reduce, Binary.littleEndian_exact]

/-- On successful I/O the exit status distinguishes whole records from
a dangling byte. Even on a malformed file the complete pixels are kept. -/
theorem file_result {input output : File.Bytes}
    (done : File.Transfer step none input output true) :
    let status := (File.Session.opened true true true).status
      (Binary.complete.model (File.transform step none input).1)
    ∃ xs, output = xs.map (fun p : Binary.Pair =>
      UInt8.ofNat ((p.1.toNat + p.2.toNat * 256 + 128) / 257)) ∧
      ((input = Binary.bytes xs ∧ status = 0) ∨
        (∃ last, input = Binary.bytes xs ++ [last] ∧ status = 3)) := by
  have written := done.correct.2 rfl
  obtain ⟨xs, whole | ⟨last, short⟩⟩ := Binary.partition input
  · subst input
    dsimp only
    rw [written, convert]
    exact ⟨xs, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · subst input
    have partialEq : File.transform step none (Binary.bytes xs ++ [last]) =
        (some last, (File.transform step none (Binary.bytes xs)).2) := by
      rw [step, Binary.transform_truncated, Binary.transform_pairs]
    dsimp only
    rw [written, partialEq, convert]
    exact ⟨xs, rfl, Or.inr ⟨last, rfl, rfl⟩⟩

end
end Sys.Gray
