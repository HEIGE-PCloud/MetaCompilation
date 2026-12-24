module
public import MLIR.Sys.Link
public import MLIR.Sys.Compile

namespace MLIR.Sys.LinkExample
@[expose] public section

def remainder : Foreign where
  name := "remainder"
  model x y := if y = 0 then none else some (x % y)

def policy := Policy.unrestricted.withLibrary remainder.link

def run := sys% (x : UInt32, y : UInt32) do
  if y == 0 then return 0
  let first ← foreign remainder x y
  let second ← foreign remainder (x + 1) y
  return first * 31 + second

def spec : Contract run policy where
  pre := fun _ _ _ => True
  post := fun ρ h hist r after events =>
    let x := ρ .here
    let y := ρ (.there .here)
    after = h ∧
      if y = 0 then r = 0 ∧ events = hist
      else r = x % y * 31 + (x+1) % y ∧
        events = remainder.event (x+1) y ((x+1) % y) :: remainder.event x y (x % y) :: hist
  correct := by
    intro ρ h hist _
    unfold run
    apply Program.wp_sound
    simp only [Program.wp, Expr.eval, Env.push]
    constructor
    · intro zero
      rw [ite_eq_left (of_decide_eq_true zero)]
      exact ⟨trivial, trivial, trivial⟩
    · intro nz first valid
      have ne := of_decide_eq_false nz
      have one : first = ρ .here % ρ (.there .here) := by
        change first = remainder.link (fun _ _ _ => 0) remainder.symbol (ρ .here) (ρ (.there .here)) at valid
        simpa [Foreign.link, remainder, ne] using valid
      rw [one]
      refine ⟨by simp [remainder, ne], ?_⟩
      intro second permitted
      have two : second = (ρ .here + 1) % ρ (.there .here) := by
        change second = remainder.link (fun _ _ _ => 0) remainder.symbol (ρ .here + 1) (ρ (.there .here)) at permitted
        simpa [Foreign.link, remainder, ne] using permitted
      rw [two, ite_eq_right ne]
      exact ⟨by simp [remainder, ne], trivial, rfl, rfl⟩

end
end MLIR.Sys.LinkExample
