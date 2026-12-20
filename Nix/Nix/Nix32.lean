module

@[expose] public section

namespace Nix

def nix32Alphabet := "0123456789abcdfghijklmnpqrsvwxyz"

-- The final zero byte lets each digit read two bytes, including at the
-- most significant end. The bound on remaining digits proves both reads safe.
def Nix32.encodeDigits (padded : ByteArray) (n : Nat) (s : String)
    (bound : n * 5 ≤ (padded.size - 1) * 8 + 4) : String :=
  match n with
  | 0 => s
  | k + 1 =>
    let bit := k * 5
    let j := bit / 8
    have h : j + 1 < padded.size := by unfold j bit; omega
    let word := padded[j].toNat + 256 * padded[j+1].toNat
    let i := (word >>> (bit % 8)) % 32
    have hi : i < nix32Alphabet.toList.toArray.size := by
      change i < 32
      exact Nat.mod_lt _ (by decide)
    Nix32.encodeDigits padded k (s.push nix32Alphabet.toList.toArray[i]) (by omega)

/-- Nix uses little-endian bytes and prints the most significant group first. -/
def encodeNix32 (bytes : ByteArray) : String :=
  Nix32.encodeDigits (bytes.push 0) ((bytes.size * 8 + 4) / 5) "" (by rw [ByteArray.size_push]; omega)

private theorem Nix32.encodeDigits_spec (padded : ByteArray) (n : Nat) (s : String)
    (bound : n * 5 ≤ (padded.size - 1) * 8 + 4)
    (hs : ∀ c ∈ s.toList, c ∈ nix32Alphabet.toList) :
    (Nix32.encodeDigits padded n s bound).length = s.length + n ∧
    ∀ c ∈ (Nix32.encodeDigits padded n s bound).toList, c ∈ nix32Alphabet.toList := by
  induction n generalizing s with
  | zero => exact ⟨rfl, hs⟩
  | succ n ih =>
    rw [Nix32.encodeDigits]
    apply And.imp _ id (ih _ _ ?_)
    · rw [String.length_push]
      omega
    · rw [String.toList_push, List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨hs, List.mem_toArray.mp (Array.getElem_mem _)⟩

theorem encodeNix32_spec (bytes : ByteArray) :
    (encodeNix32 bytes).length = (bytes.size * 8 + 4) / 5 ∧
    ∀ c ∈ (encodeNix32 bytes).toList, c ∈ nix32Alphabet.toList := by
  unfold encodeNix32
  simpa using Nix32.encodeDigits_spec (bytes.push 0) ((bytes.size * 8 + 4) / 5) ""
    (by rw [ByteArray.size_push]; omega) (by simp)

-- The length of the XOR-folded digest is independent of the input length.
def Nix32.foldDigest (bytes : ByteArray) : Vector UInt8 20 := Id.run do
  let mut acc := Vector.replicate 20 (0 : UInt8)
  for h : i in [:bytes.size] do
    let j := i % 20
    acc := acc.set j (acc[j] ^^^ bytes[i])
  return acc

/-- The 32-character hash part of a Nix store basename. -/
def storeHash (bytes : ByteArray) := encodeNix32 ⟨(Nix32.foldDigest bytes).toArray⟩

theorem storeHash_spec (bytes : ByteArray) :
    (storeHash bytes).length = 32 ∧
    ∀ c ∈ (storeHash bytes).toList, c ∈ nix32Alphabet.toList := by
  have h : (ByteArray.mk (Nix32.foldDigest bytes).toArray).size = 20 :=
    (Nix32.foldDigest bytes).size_toArray
  unfold storeHash
  have spec := encodeNix32_spec ⟨(Nix32.foldDigest bytes).toArray⟩
  rw [h] at spec
  exact spec

end Nix
