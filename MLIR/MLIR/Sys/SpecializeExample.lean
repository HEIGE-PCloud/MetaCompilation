module
public import MLIR.Sys.Specialize
public import MLIR.Sys.Syntax
public import MLIR.Sys.Storage

namespace MLIR.Sys.Scratch
open Storage
@[expose] public section

/-- Use a caller-supplied scratch word if available, otherwise obtain a
temporary cell from the allocator. -/
def run := sys% (s : Slice, i : UInt32, x : UInt32) do
  let n ← length s
  if i < n then
    set s i x
    get s i
  else
    let tmp ← alloc
    write tmp x
    let y ← read tmp
    free tmp
    return y

def direct := sys% (s : Slice, i : UInt32, x : UInt32) do
  set s i x
  get s i

def spec : Contract run Policy.unrestricted where
  pre := fun ρ h _ => ρ (.there .here) < (ρ .here).size ∧
    ∃ owned f, Raw (ρ .here) h owned f
  post := fun ρ h hist y h' events =>
    let i := ρ (.there .here)
    let x := ρ (.there (.there .here))
    y = x ∧ events = hist ∧ Storage.Frame (ρ .here) h h' ∧
      ∀ owned f, Raw (ρ .here) h owned f →
        Raw (ρ .here) h' owned (Cells.write f i.toNat x)
  correct := by
    rintro ρ h hist ⟨bound, owned, f, raw⟩
    let i := ρ (.there .here)
    let x := ρ (.there (.there .here))
    obtain ⟨after, store, updated, frame⟩ := raw.write i x rfl bound
    have load := updated.load i rfl bound (x := x.toBitVec) (by simp [Cells.write])
    unfold run
    sys_wp
    refine ⟨_, _, raw.length, fun _ => ?_, fun bad => False.elim ((UInt32.not_le.mpr bound) bad)⟩
    refine ⟨_, store, _, _, load, rfl, frame, ?_⟩
    constructor <;> intro g same <;> obtain ⟨rfl, rfl⟩ := raw.unique same <;> exact updated

def specialization : Replacement run (fun ρ h => spec.pre ρ h []) :=
  .inBounds _ _ _ _ direct (by
    rintro ρ h ⟨bound, _, _, raw⟩
    exact ⟨raw.length, bound⟩)

def compiled (t : SSA.Target) := compileReplacement t spec.certify specialization

end
end MLIR.Sys.Scratch
