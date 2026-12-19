module

public import Nix.Recipe

@[expose] public section

namespace Nix

/-- A sequence of recipes. Each registered output determines the rest of the plan. -/
inductive Plan (α : Type) where
  | done (value : α)
  | step (job : Recipe) (next : Output → Plan α)

namespace Plan

def bind (p : Plan α) (f : α → Plan β) : Plan β :=
  match p with
  | .done a => f a
  | .step d k => .step d (fun o => bind (k o) f)

instance : Monad Plan where
  pure := .done
  bind := bind

def run {m : Type → Type} [Monad m] (handle : Recipe → m Output) (p : Plan α) : m α :=
  match p with
  | .done a => pure a
  | .step d k => do run handle (k (← handle d))

/-- Interpreting two composed plans agrees with sequencing their interpretations. -/
theorem run_bind {m : Type → Type} [Monad m] [LawfulMonad m]
    (handle : Recipe → m Output) (p : Plan α) (f : α → Plan β) :
    run handle (p >>= f) = (run handle p >>= fun a => run handle (f a)) := by
  change run handle (bind p f) = _
  induction p with
  | done => simp [bind, run]
  | step d k ih => simp [bind, run, ih, bind_assoc]

end Plan

def derivation (job : Recipe) : Plan Output := .step job .done

end Nix
