module
public import Sys.Constants
public import Sys.Prune

open MetaCompilation.Runtime

namespace Sys
@[expose] public section
namespace Program

def known : Program Γ a → Option (Expr Γ a)
  | .ret e => some e
  | _ => none

/-- The cache can assume the result of a pure binding. Every other
action requires the continuation proof for arbitrary returned values. -/
theorem bind_known (action : Program Γ a) (ρ : Env Γ)
    (f g : Value a → Sys (Value b))
    (eq : ∀ x, (∀ e, action.known = some e → e.eval ρ = x) → f x = g x) :
    (action.denote ρ >>= f) = (action.denote ρ >>= g) := by
  cases h : action.known with
  | none => rw [funext fun x => eq x (by simp [h])]
  | some e =>
    have he : action = .ret e := by
      unfold known at h
      split at h <;> cases h
      rfl
    subst action
    simp only [denote, pure_bind]
    exact eq _ (by simp [known])

def optimize (c : Available Γ) : Program Γ a → Program Γ a
  | .ret x => .ret (c.visit x).simplify
  | .bind action next => prune (.bind (action.optimize c) (next.optimize (c.push action.known)))
  | .call callee args => .call (callee.optimize .empty) args
  | .fold count init body => prune (.fold (c.visit count).simplify (c.visit init).simplify (body.optimize ((c.push none).push none)))
  | .switch tag left right => prune (.switch (c.visit tag).simplify (left.optimize c) (right.optimize c))
  | .branch test yes no => prune (.branch (c.visit test).simplify (yes.optimize c) (no.optimize c))
  | .length s => .length (c.visit s).simplify
  | .get s i => .get (c.visit s).simplify (c.visit i).simplify
  | .set s i x => .set (c.visit s).simplify (c.visit i).simplify (c.visit x).simplify
  | .borrow writable s i n => .borrow writable (c.visit s).simplify (c.visit i).simplify (c.visit n).simplify
  | .reborrow shared w i n => .reborrow shared (c.visit w).simplify (c.visit i).simplify (c.visit n).simplify
  | .width w => .width (c.visit w).simplify
  | .peek w i => .peek (c.visit w).simplify (c.visit i).simplify
  | .poke w i x => .poke (c.visit w).simplify (c.visit i).simplify (c.visit x).simplify
  | .alloc => .alloc
  | .attempt n yes no => .attempt (c.visit n).simplify (yes.optimize (c.push none)) (no.optimize c)
  | .allocSlice n => .allocSlice (c.visit n).simplify
  | .release s => .release (c.visit s).simplify
  | .rmw kind s i x => .rmw kind (c.visit s).simplify (c.visit i).simplify (c.visit x).simplify
  | .dot4 args => .dot4 args
  | .foreign decl x y => .foreign decl (c.visit x).simplify (c.visit y).simplify
  | .check expected test => .check expected (c.visit test).simplify
  | .checkedDiv x y => .checkedDiv (c.visit x).simplify (c.visit y).simplify

theorem optimize_denote {ρ : Env Γ} {c : Available Γ} (hc : c.Valid ρ) (x : Program Γ a) :
    (x.optimize c).denote ρ = x.denote ρ := by
  induction x <;> simp only [optimize, prune_denote, denote, Expr.eval_simplify, hc.visit]
  case bind action next ih ik =>
    rw [ih hc]
    apply bind_known
    intro x hx
    exact ik (hc.push hx)
  case call _ _ ih => exact ih (Available.empty_valid _)
  case fold _ _ _ ih =>
    congr 1
    funext i x
    apply ih
    apply Available.Valid.push
    · exact hc.push (by simp)
    · simp
  case attempt _ _ _ ih ik =>
    rw [Expr.eval_simplify, hc.visit, ik hc]
    congr 1
    funext r
    split
    · congr 1
      funext base
      exact ih (hc.push (by simp))
    · rfl
  case branch _ _ _ ih ik | switch _ _ _ ih ik => rw [ih hc, ik hc]

theorem optimize_supported (x : Program Γ a) (c : Available Γ) (h : x.Supported p t) :
    (x.optimize c).Supported p t := by
  induction x <;> simp only [optimize, Supported] at * <;> try trivial
  case bind _ _ ih ik | branch _ _ _ ih ik | switch _ _ _ ih ik =>
    exact prune_supported _ ⟨ih _ h.1, ik _ h.2⟩
  case attempt _ _ _ ih ik => exact ⟨h.1, ih _ h.2.1, ik _ h.2.2⟩
  case call _ _ ih => exact ih _ h
  case fold _ _ _ ih => exact prune_supported _ (ih _ h)

end Program

def optimize : Pass where
  rewrite e := Program.optimize .empty e
  sound e ρ := Program.optimize_denote (Available.empty_valid ρ) e
  preserves e _ h := Program.optimize_supported e _ h

end
end Sys
