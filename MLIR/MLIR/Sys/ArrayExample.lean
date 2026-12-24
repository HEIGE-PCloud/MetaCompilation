module
public import MLIR.Sys.Array
public import MLIR.Sys.Compile

namespace MLIR.Sys.Tables
@[expose] public section

def mix : PureFn UInt32 UInt32 where
  program := sys% (x : UInt32) do return x * 2654435761
  model := fun x => x * 2654435761
  correct := by
    intro x ρ h hist p arg
    sys_wp
    rw [arg]
    rfl

def shift : PureFn UInt32 UInt32 where
  program := sys% (x : UInt32) do return (x <<< 5) + 7
  model := fun x => (x <<< 5) + 7
  correct := by
    intro x ρ h hist p arg
    sys_wp
    rw [arg]
    rfl

def element := mix.andThen shift

/-- Fill all words and use a compile-time index to retrieve the requested element. -/
def build (n : UInt32) (i : Fin n.toNat) :=
  let fill := WordArray.tabulate n element
  let select := WordArray.atIndex i
  sys% (a : WordArray n) do
    call fill a
    call select a

def spec (n : UInt32) (i : Fin n.toNat) : Contract (build n i) Policy.unrestricted where
  pre := fun ρ h _ => (ρ .here).size = n ∧ ∃ f, Storage.Raw (ρ .here) h false f
  post := fun ρ h hist result after events =>
    result = element.model (UInt32.ofNat i.val) ∧
    WordArray.Models (ρ .here) after (fun j : Fin n.toNat => element.model (UInt32.ofNat j.val)) ∧
    Storage.Frame (ρ .here) h after ∧ events = hist
  correct := by
    intro ρ h hist pre
    unfold build
    sys_wp
    apply (WordArray.tabulateSpec n element false _).use
    · exact pre
    rintro _ after _ ⟨filled, _, frame, rfl⟩
    apply (WordArray.atSpec (fun j => element.model (UInt32.ofNat j.val)) i _).use
    · exact filled
    rintro x _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, filled, frame, rfl⟩

def exampleSpec := spec 257 ⟨256, by decide⟩

end
end MLIR.Sys.Tables
