module
public import Sys.Box

open MetaCompilation.Runtime

namespace Sys.Box
@[expose] public section

def exampleProgram := sys% (x : UInt32, y : UInt32) do
  let box ← call create x
  let old ← call replace box y
  let current ← call get box
  call destroy box
  return old * 31 + current

def exampleSpec : Contract exampleProgram Policy.reliable where
  pre := fun _ _ _ => True
  post := fun ρ h hist r after events =>
    r = ρ .here * 31 + ρ (.there .here) ∧ events = ⟨.allocate 1, true⟩ :: hist ∧
    after.size = h.size + 1 ∧ after[h.size]? = some none ∧
    ∀ i, i < h.size → after[i]? = h[i]?
  correct := by
    intro ρ h hist _
    unfold exampleProgram
    sys_wp
    apply createSpec.use
    · trivial
    rintro box h1 _ ⟨own, id, size, same, rfl⟩
    apply (replaceSpec (ρ .here) _).use
    · exact own
    rintro _ h2 _ ⟨rfl, updated, write, rfl⟩
    apply (getSpec (ρ (.there .here)) _).use
    · exact updated
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    apply (destroySpec (ρ (.there .here)) _).use
    · exact updated
    rintro _ after _ ⟨dead, retired, rfl⟩
    refine ⟨rfl, rfl, retired.size.trans (write.size.trans size), ?_, ?_⟩
    · rw [← id]; exact dead
    intro i hi
    have ne : box.base.id ≠ i := id.symm ▸ Nat.ne_of_gt hi
    exact (retired.other i ne).trans ((write.other i ne).trans (same i hi))

end
end Sys.Box
