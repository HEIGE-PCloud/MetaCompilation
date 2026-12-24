module
public import MLIR.Source.PairLower

open MetaCompilation.Runtime

namespace MLIR.Source.Mut
open SSA
@[expose] public section

def sequence (first second : Func t Args []) : Func t Args [] := .single <|
  ssa% (a : MemRef.vector) {
    let () := (first.call) (a);
    let () := (second.call) (a);
    return ()
  }

/-- The second call receives the first call's heap, with the same descriptor. -/
theorem sequence_ok {first second : Func t Args []} {ρ : Vals t Args}
    (left : first.eval ρ h = .ok (.nil, h₁))
    (right : second.eval ρ h₁ = .ok (.nil, h₂)) :
    (sequence first second).eval ρ h = .ok (.nil, h₂) := by
  match ρ with
  | ᵖ[a] =>
    simp only [sequence, Func.single, Func.eval, SSA.Block.namedLet, SSA.Block.letE,
      SSA.Block.eval, Pack.select, Pack.get, Func.call, bind, Except.bind] at *
    rw [left]
    simp only [Pack.get, Pack.append, right]
    rfl

def Program.lower (t : Target) : Program → Func t Args []
  | .pairs p => p.lower t
  | .seq f g => sequence (f.lower t) (g.lower t)

theorem Program.lower_correct (p : Program) {xs ys : Slice} {r : Ref} {b : Buffer} {h : Heap}
    (rep : VectorRep t h r b xs) (ok : p.eval xs = some ys) :
    ys.length = xs.length ∧ Effect t r xs.length h b ys
      ((p.lower t).eval ᵖ[View.vector r xs.length] h) := by
  induction p generalizing xs ys h b with
  | pairs body => exact body.lower_correct rep ok
  | seq f g first second =>
    rw [eval] at ok
    cases step : f.eval xs with
    | none => simp [step] at ok
    | some mid =>
      obtain ⟨len₁, h₁, b₁, run₁, rep₁, frame₁⟩ := first rep step
      obtain ⟨len₂, h₂, b₂, run₂, rep₂, frame₂⟩ :=
        second rep₁ (show g.eval mid = some ys by simpa [step] using ok)
      rw [len₁] at len₂ run₂ frame₂
      exact ⟨len₂, h₂, b₂, sequence_ok run₁ run₂, rep₂, frame₁.trans frame₂⟩

structure Compiled (t : Target) (src : Certified P Q) where
  target : SSA.Verified (inputs t P) []
  refines : ∀ xs h r b, P xs → VectorRep t h r b xs →
    ∃ ys, src.program.eval xs = some ys ∧ Q xs ys ∧ ys.length = xs.length ∧
      Effect t r xs.length h b ys (target.code.eval ᵖ[View.vector r xs.length] h)

def compile (t : Target) (src : Certified P Q) : Compiled t src where
  target := {
    code := src.program.lower t
    safe := by
      rintro _ h ⟨xs, r, b, pre, rep, rfl⟩
      obtain ⟨ys, run, _⟩ := src.correct xs pre
      obtain ⟨_, h', _, result, _⟩ := src.program.lower_correct rep run
      exact ⟨.nil, h', result⟩
  }
  refines := by
    intro xs h r b pre rep
    obtain ⟨ys, run, _, post⟩ := src.correct xs pre
    exact ⟨ys, run, post, src.program.lower_correct rep run⟩

end
end MLIR.Source.Mut
