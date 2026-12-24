module

public import MLIR.Sys.GPUEmit
public import MLIR.Sys.Automation
public import MLIR.Sys.Syntax
public import MLIR.Sys.Compile

namespace MLIR.Sys.GPU
open Matrix Storage
@[expose] public section

def scalar := sys% (src : Slice, dst : Slice, rows : UInt32, cols : UInt32) do
  for j in [:cols] do
    for i in [:rows] do
      let word ← get src (i * cols + j)
      set dst (j * rows + i) word

def transposed (a : Data) : Data := fun j i => a i j

def spec (a : Data) (own : Bool) : Contract scalar Policy.unrestricted where
  pre := fun ρ h _ =>
    let m := (ρ (.there (.there .here))).toNat
    let n := (ρ (.there (.there (.there .here)))).toNat
    let dst := ρ (.there .here)
    Input (ρ .here) h .rows m n a ∧ dst.size.toNat = n * m ∧
      dst.base.id ≠ (ρ .here).base.id ∧ ∃ f, Raw dst h own f
  post := fun ρ h hist _ after events =>
    let m := (ρ (.there (.there .here))).toNat
    let n := (ρ (.there (.there (.there .here)))).toNat
    let dst := ρ (.there .here)
    events = hist ∧ Input dst after .rows n m (transposed a) ∧
      Storage.Frame dst h after ∧ ∃ f, Raw dst after own f
  correct := by
    rintro ρ h hist ⟨src, size, apart, f, raw⟩
    let m := ρ (.there (.there .here))
    let n := ρ (.there (.there (.there .here)))
    let done := fun k heap trace =>
      Matrix.Written (ρ (.there .here)) h heap own n.toNat m.toNat (transposed a) k ∧ trace = hist
    unfold scalar
    sys_wp
    sys_loop (fun j _ => done (j * m.toNat))
    · rw [Nat.zero_mul]
      exact ⟨Matrix.Written.initial size raw, rfl⟩
    · rintro j hj _ heap _ ⟨w, rfl⟩
      have col : (UInt32.ofNat j).toNat = j := by grind
      sys_wp
      sys_loop (fun i _ => done (j * m.toNat + i))
      · exact ⟨w, rfl⟩
      · rintro i hi _ cur _ ⟨w', rfl⟩
        have row : (UInt32.ofNat i).toNat = i := by grind
        have ri : (UInt32.ofNat i).toNat < m.toNat := by rwa [row]
        have cj : (UInt32.ofNat j).toNat < n.toNat := by rwa [col]
        sys_wp
        have load := (src.stable w'.frame apart).row ri cj
        rw [← col, ← row] at w'
        obtain ⟨after, stored, next⟩ := w'.store cj ri
        rw [row, col] at next
        exact ⟨_, _, load, after, stored, next, rfl⟩
      · intro _ after ev ok
        rw [Nat.succ_mul]
        exact ok
    · rintro _ after _ ⟨w, rfl⟩
      exact ⟨rfl, w.finish⟩

def compiled (t : SSA.Target) :=
  Sys.compile t (Contract.snapshots (fun x : Data × Bool => spec x.1 x.2)).certify

/-- Every certified tile agrees with the scalar Sys postcondition at each
output coordinate, including partially occupied boundary workgroups. -/
theorem Kernel.agrees (k : Kernel) (a : Data) (m n : Nat) (src dst : Nat → UInt32)
    (input : ∀ i j, i < m → j < n → src (i * n + j) = a i j)
    (stage : Staged k.tile m n src shared) (out : GPU.Written k.tile m n shared dst)
    (hi : i < m) (hj : j < n) : dst (j * m + i) = transposed a j i :=
  (k.safe.refines m n _ _ _ stage out i j hi hj).trans (input i j hi hj)

end
end MLIR.Sys.GPU
