module
import MLIR.Sys.Builder
import MLIR.Sys.Examples

namespace MLIR.Sys.Builder.Tests

/-- Each branch receives the condition that makes its next action safe. -/
def divide : Builder.Task [.u32, .u32] .u32 Policy.unrestricted
    (fun _ _ _ => True)
    (fun ρ h hist x h' events =>
      x = (if ρ (.there .here) = 0 then 0 else ρ .here / ρ (.there .here)) ∧
      h' = h ∧ events = hist) := by
  refine Builder.branch (.eq (.var (.there .here)) (.const 0)) ?_ ?_
  · refine Builder.ret (.const 0) ?_
    rintro _ ρ h hist ⟨⟨rfl, _⟩, zero⟩
    simp [Expr.eval] at zero
    simp [Expr.eval, of_decide_eq_true zero]
  · refine Builder.finish (sys% (x : UInt32, d : UInt32) do checkedDiv x d) ?_
    rintro _ ρ h hist ⟨⟨rfl, _⟩, nz⟩
    simp [Expr.eval] at nz
    simp [Program.wp, Expr.eval, of_decide_eq_false nz]

example : divide.program = (sys% (x : UInt32, d : UInt32) do
    if d == 0 then return 0 else checkedDiv x d) := rfl

example := compile .p32 divide.contract.certify

/-- Use the callee's contract for both the call and the continuation.
The syntax is independent of the logical list. -/
def scaledSum : Builder.Task [.slice, .u32] .u32 Policy.unrestricted
    (fun ρ h _ => ∃ xs, (ρ .here).Models h xs)
    (fun ρ h hist x h' events =>
      h' = h ∧ events = hist ∧ ∀ xs, (ρ .here).Models h xs →
        x = xs.foldl (· + ·) 0 * ρ (.there .here)) := by
  refine Builder.call Examples.sumSpec (.cons .here .nil) ?_ ?_
  · exact fun _ _ _ _ pre => pre.2
  refine Builder.ret (.mul (.var .here) (.var (.there (.there .here)))) ?_
  rintro _ _ _ _ ⟨ρ, h, hist, total, rfl, ⟨rfl, _⟩, rfl, rfl, result⟩
  exact ⟨rfl, rfl, fun xs rep => congrArg (· * ρ (.there .here)) (result xs rep)⟩

example := compile .p64 scaledSum.contract.certify

def countUp : Builder.Task [.u32] .u32 Policy.unrestricted
    (fun _ _ _ => True)
    (fun ρ h hist x h' events => x = ρ .here ∧ h' = h ∧ events = hist) := by
  refine Builder.fold (.var .here) (.const 0)
    (fun g ρ i x h hist => g = (@ρ, h, hist) ∧ x = UInt32.ofNat i) ?_ ?_ ?_
  · rintro _ ρ h hist ⟨rfl, _⟩
    exact ⟨rfl, rfl⟩
  · refine Builder.ret (.add (.var (.there .here)) (.const 1)) ?_
    rintro ⟨g, ρ, i⟩ _ h hist ⟨acc, rfl, _, same, rfl⟩
    exact ⟨same, (UInt32.ofNat_add i 1).symm⟩
  · rintro _ ρ acc h hist ⟨rfl, rfl⟩
    simp [Expr.eval]

example := compile .p32 countUp.contract.certify

end MLIR.Sys.Builder.Tests
