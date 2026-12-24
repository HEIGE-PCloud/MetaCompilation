module
public import Sys.Automation

/-! Build typed code by refining a source specification. A ghost parameter
remembers facts about the caller while the local environment grows. None
of the syntax produced here can depend on a proof or on the ghost value. -/
open MetaCompilation.Runtime

namespace Sys
@[expose] public section

structure Builder (Γ : List Ty) (t : Ty) (p : Policy) {σ : Type}
    (P : σ → Env Γ → Heap → History → Prop) (Q : σ → Post (Value t)) where
  program : Program Γ t
  correct : ∀ s ρ h hist, P s ρ h hist → (program.denote ρ).Triple p h hist (Q s)

namespace Builder
variable {Γ Δ : List Ty} {t a : Ty} {p : Policy} {σ : Type}
  {P : σ → Env Γ → Heap → History → Prop} {Q : σ → Post (Value t)}

/-- Supply a final expression after all side effects have been handled. -/
def ret (e : Expr Γ t)
    (done : ∀ s ρ h hist, P s ρ h hist → Q s (e.eval ρ) h hist) : Builder Γ t p P Q :=
  ⟨.ret e, fun s ρ h hist pre => triple_pure (done s ρ h hist pre)⟩

/-- Embed a whole typed fragment and expose its source obligations. -/
def finish (code : Program Γ t)
    (ok : ∀ s ρ h hist, P s ρ h hist → code.wp p ρ h hist (Q s)) : Builder Γ t p P Q :=
  ⟨code, fun s ρ h hist pre => code.wp_sound p ρ h hist _ (ok s ρ h hist pre)⟩

def branch (test : Expr Γ .bool)
    (yes : Builder Γ t p (fun s ρ h hist => P s ρ h hist ∧ test.eval ρ = true) Q)
    (no : Builder Γ t p (fun s ρ h hist => P s ρ h hist ∧ test.eval ρ = false) Q) :
    Builder Γ t p P Q where
  program := .branch test yes.program no.program
  correct := by
    intro s ρ h hist pre
    rw [Program.denote]
    cases testVal : test.eval ρ
    · exact no.correct s ρ h hist ⟨pre, testVal⟩
    · exact yes.correct s ρ h hist ⟨pre, testVal⟩

/-- The continuation has the result in scope, plus the original facts
and the exact postcondition of the step. -/
def After (P : σ → Env Γ → Heap → History → Prop)
    (R : Env Γ → Heap → History → Post (Value a))
    (s : σ) (ρ' : Env (a :: Γ)) (h' : Heap) (events : History) : Prop :=
  ∃ ρ h hist x, Eq (α := Env (a :: Γ)) @ρ' (Env.push ρ x) ∧ P s ρ h hist ∧ R ρ h hist x h' events

def step {code : Program Γ a} (spec : Contract code p)
    (ok : ∀ s ρ h hist, P s ρ h hist → spec.pre ρ h hist)
    (next : Builder (a :: Γ) t p (After P spec.post) Q) : Builder Γ t p P Q where
  program := .bind code next.program
  correct := by
    intro s ρ h hist pre
    rw [Program.denote]
    apply Triple.bind
    apply spec.use (ok s ρ h hist pre)
    intro x h' events post
    exact next.correct s _ _ _ ⟨ρ, h, hist, x, rfl, pre, post⟩

def call {code : Program Δ a} (spec : Contract code p) (args : Args Γ Δ)
    (ok : ∀ s ρ h hist, P s ρ h hist → spec.pre (args.eval ρ) h hist)
    (next : Builder (a :: Γ) t p (After P (fun ρ => spec.post (args.eval ρ))) Q) :
    Builder Γ t p P Q :=
  step (code := .call code args) {
    pre := fun ρ => spec.pre (args.eval ρ)
    post := fun ρ => spec.post (args.eval ρ)
    correct := fun ρ h hist pre => by rw [Program.denote]; exact spec.correct _ h hist pre
  } ok next

/-- Supply the invariant once. The body receives its index bound and a
proof of the invariant for the current accumulator. -/
def fold (count : Expr Γ .u32) (init : Expr Γ t)
    (inv : σ → Env Γ → Nat → Post (Value t))
    (start : ∀ s ρ h hist, P s ρ h hist → inv s ρ 0 (init.eval ρ) h hist)
    (body : Builder (.u32 :: t :: Γ) t p
      (fun (g : σ × Env Γ × Nat) localEnv h hist =>
        ∃ acc, Eq (α := Env (.u32 :: t :: Γ)) @localEnv (Env.iter g.2.1 g.2.2 acc) ∧
          g.2.2 < (count.eval g.2.1).toNat ∧ inv g.1 g.2.1 g.2.2 acc h hist)
      (fun g => inv g.1 g.2.1 (g.2.2 + 1)))
    (done : ∀ s ρ acc h hist, inv s ρ (count.eval ρ).toNat acc h hist → Q s acc h hist) :
    Builder Γ t p P Q where
  program := .fold count init body.program
  correct := by
    intro s ρ h hist pre
    apply Program.wp_sound
    rw [Program.wp]
    refine ⟨inv s ρ, start s ρ h hist pre, ?_, done s ρ⟩
    intro i lt acc heap events holds
    exact body.correct (s, ρ, i) _ _ _ ⟨acc, rfl, lt, holds⟩

/-- A top-level builder remembers the original arguments, heap and history. -/
abbrev Task (Γ : List Ty) (t : Ty) (p : Policy)
    (pre : Env Γ → Heap → History → Prop)
    (post : Env Γ → Heap → History → Post (Value t)) :=
  Builder Γ t p (fun (g : Env Γ × Heap × History) ρ h hist => g = (@ρ, h, hist) ∧ pre ρ h hist)
    (fun g => post g.1 g.2.1 g.2.2)

def contract (b : Task Γ t p pre post) : Contract b.program p :=
  ⟨pre, post, fun ρ h hist hpre => b.correct (@ρ, h, hist) ρ h hist ⟨rfl, hpre⟩⟩

end Builder
end
end Sys
