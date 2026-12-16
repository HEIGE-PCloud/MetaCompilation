module

@[expose] public section

namespace MetaCompilation

/-- A pure program of requests. Each response determines the rest of the program. -/
inductive Plan (Request Response α : Type) where
  | done (value : α)
  | step (job : Request) (next : Response → Plan Request Response α)

namespace Plan

variable {Request Response : Type}

def bind (p : Plan Request Response α) (f : α → Plan Request Response β) : Plan Request Response β :=
  match p with
  | .done a => f a
  | .step d k => .step d (fun o => bind (k o) f)

instance : Monad (Plan Request Response) where
  pure := .done
  bind := bind

def run {m : Type → Type} [Monad m] (handle : Request → m Response) (p : Plan Request Response α) : m α :=
  match p with
  | .done a => pure a
  | .step d k => do run handle (k (← handle d))

/-- Interpreting two composed plans agrees with sequencing their interpretations. -/
theorem run_bind {m : Type → Type} [Monad m] [LawfulMonad m]
    (handle : Request → m Response) (p : Plan Request Response α) (f : α → Plan Request Response β) :
    run handle (p >>= f) = (run handle p >>= fun a => run handle (f a)) := by
  change run handle (bind p f) = _
  induction p with
  | done => simp [bind, run]
  | step d k ih => simp [bind, run, ih, bind_assoc]

end Plan

end MetaCompilation
