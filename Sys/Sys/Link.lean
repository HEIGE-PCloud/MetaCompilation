module
public import Sys.Safety
public import Sys.Syntax

open MetaCompilation.Runtime

namespace Sys.Foreign
@[expose] public section

/-- Associate a symbol with its mathematical result, using zero outside
the domain. The source contract still requires a defined result. -/
def link (f : Foreign) (rest : Library := fun _ _ _ => 0) : Library :=
  fun name x y => if name = f.symbol then (f.model x y).getD 0 else rest name x y

def Agrees (f : Foreign) (lib : Library) : Prop :=
  ∀ x y z, f.model x y = some z → lib f.symbol x y = z

theorem agrees_link (f : Foreign) (rest : Library) : f.Agrees (f.link rest) := by
  intro x y z eq
  simp [link, eq]

theorem Agrees.extend {f g : Foreign} {lib : Library} (agree : f.Agrees lib)
    (distinct : f.symbol ≠ g.symbol) : f.Agrees (g.link lib) := by
  intro x y z eq
  simpa only [link, ite_eq_right distinct] using agree x y z eq

def wrapper (f : Foreign) := sys% (x : UInt32, y : UInt32) do foreign f x y

def event (f : Foreign) (x y z : UInt32) : Event := ⟨.foreign f.symbol x y, z⟩

/-- Once the library supplies the declared result on the domain, a call
only requires a domain proof. Record the actual result in the history. -/
def spec (f : Foreign) (base : Policy) (lib : Library) (agree : f.Agrees lib) :
    Contract f.wrapper (base.withLibrary lib) where
  pre := fun ρ _ _ => (f.model (ρ .here) (ρ (.there .here))).isSome
  post := fun ρ h hist result after events =>
    f.model (ρ .here) (ρ (.there .here)) = some result ∧ after = h ∧
      events = f.event (ρ .here) (ρ (.there .here)) result :: hist
  correct := by
    intro ρ h hist defined
    obtain ⟨z, found⟩ := Option.isSome_iff_exists.mp defined
    unfold wrapper
    apply Program.wp_sound
    rw [Program.wp]
    intro reply allowed
    have correct : reply = z :=
      Eq.trans (show reply = lib f.symbol (ρ .here) (ρ (.there .here)) from allowed)
        (agree _ _ _ found)
    rw [correct]
    exact ⟨found, found, rfl, rfl⟩

end
end Sys.Foreign
