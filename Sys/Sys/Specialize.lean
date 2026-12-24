module
public import Sys.Available

open MetaCompilation.Runtime

namespace Sys
@[expose] public section

theorem observe_bind_ok (f : Exec α) (ok : f h = .ok (x, h)) (k : α → Sys β) (n : Nat) :
    (atomic f >>= k).observe n h = (k x).observe n h := by
  cases n with
  | zero => simp
  | succ n =>
    change ((atomic f).observe (n+1) h).bind k = _
    simp only [atomic, ok, Trace.bind]

/-- Specialize a safe index test. The fast arm may still read or mutate
memory. Eliminating the length binding requires a checked renaming. -/
def Replacement.inBounds {P : Env Γ → Heap → Prop} (s : Expr Γ .slice) (i : Var Γ .u32)
    (fast slow : Program (.u32 :: Γ) a) (reduced : Program Γ a)
    (bound : ∀ ρ h, P ρ h →
      (s.eval ρ).length h = .ok ((s.eval ρ).size, h) ∧ ρ i < (s.eval ρ).size)
    (rename : fast.remap Renaming.drop = some reduced := by rfl) :
    Replacement (.bind (.length s) (.branch (.lt (.var (.there i)) (.var .here)) fast slow)) P where
  program := reduced
  correct := by
    intro ρ h pre n
    obtain ⟨live, lt⟩ := bound ρ h pre
    simp only [Program.denote, observe_bind_ok _ live, Expr.eval, Env.push, lt, decide_true,
      ite_true]
    rw [Program.remap_denote (Renaming.drop_rel ρ (a := .u32) (s.eval ρ).size) rename]
  preserves _ _ ok := Program.remap_supported rename ok.2.1

end
end Sys
