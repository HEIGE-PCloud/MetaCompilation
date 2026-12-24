module
public import Sys.Handle

open MetaCompilation.Runtime

namespace Sys.Vec.Handle
@[expose] public section

def exampleProgram := sys% (x : UInt32, y : UInt32, i : UInt32, fallback : UInt32) do
  let zero := 0
  let empty ← call create zero
  let first ← call append empty x
  let both ← call append first y
  let result ← call get? both i
  call destroy both
  match result with
  | none => return fallback
  | some value => return value

def exampleSpec (t : IndexWidth) : Contract exampleProgram (allocator t) where
  pre := fun _ _ _ => True
  post := fun ρ _ _ result _ _ =>
    result = ([ρ .here, ρ (.there .here)][(ρ (.there (.there .here))).toNat]?).getD
      (ρ (.there (.there (.there .here))))
  correct := by
    intro ρ h hist _
    unfold exampleProgram Program.matchOption
    sys_wp
    apply (createSpec t).use
    · change 4 * (0 : UInt32).toNat < t.limit
      cases t <;> decide
    rintro v _ _ ⟨empty, _⟩
    apply (appendSpec [] t).use
    · exact ⟨empty, fun _ => by cases t <;> simp [CanGrow, growth, IndexWidth.limit, IndexWidth.bits]⟩
    rintro a _ _ ⟨one, _⟩
    apply (appendSpec [ρ .here] t).use
    · exact ⟨one, fun _ => by cases t <;> simp [CanGrow, growth, IndexWidth.limit, IndexWidth.bits]⟩
    rintro b _ _ ⟨two, _⟩
    let xs : List UInt32 := [ρ .here, ρ (.there .here)]
    apply (getSpec xs _).use
    · exact two
    rintro opt _ _ ⟨rfl, rfl, read⟩
    apply (destroySpec xs _).use
    · exact two
    intro _ _ _ _
    change opt = Representation.pack xs[(ρ (.there (.there .here))).toNat]? at read
    rw [read]
    cases xs[(ρ (.there (.there .here))).toNat]?
    · left
      refine ⟨rfl, ?_⟩
      rfl
    · right
      refine ⟨rfl, ?_⟩
      rfl

end
end Sys.Vec.Handle
