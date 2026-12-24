module
public import Sys.Syntax
public import Sys.Safety

/-! First-order source functions with a pure Lean specification. Only
the typed program is lowered. The mathematical function and proof are
compile-time arguments that can be reused across specializations. -/
open MetaCompilation.Runtime

namespace Sys
@[expose] public section

structure PureFn (α β : Type) [Representation α] [Representation β] where
  program : Program [reprTy α] (reprTy β)
  model : α → β
  correct : ∀ (x : α) (ρ : Env [reprTy α]) h hist (p : Policy),
    ρ .here = Representation.pack x →
    (program.denote ρ).Triple p h hist
      (fun y h' events => y = Representation.pack (model x) ∧ h' = h ∧ events = hist)

namespace PureFn
variable {α β γ : Type} [Representation α] [Representation β] [Representation γ]

def spec (f : PureFn α β) (x : α) (p : Policy) : Contract f.program p where
  pre := fun ρ _ _ => ρ .here = Representation.pack x
  post := fun _ h hist y h' events => y = Representation.pack (f.model x) ∧ h' = h ∧ events = hist
  correct := fun ρ h hist => f.correct x ρ h hist p

def identity (α : Type) [Representation α] : PureFn α α where
  program := sys% (x : α) do return x
  model := id
  correct := fun _ _ _ _ _ eq => triple_pure ⟨eq, rfl, rfl⟩

def andThen (f : PureFn α β) (g : PureFn β γ) : PureFn α γ where
  program :=
    let first := f.program
    let second := g.program
    sys% (x : α) do
      let y ← x.first
      y.second
  model := g.model ∘ f.model
  correct := by
    intro x ρ h hist p eq
    sys_wp
    apply (f.spec x p).use
    · exact eq
    rintro y _ _ ⟨rfl, rfl, rfl⟩
    exact g.correct (f.model x) _ _ _ p rfl

def swap (α β : Type) [Representation α] [Representation β] : PureFn (α × β) (β × α) where
  program := sys% (pair : α × β) do return (snd pair, fst pair)
  model := Prod.swap
  correct := by
    intro x ρ h hist p eq
    apply triple_pure
    simp only [Expr.eval, eq]
    exact ⟨rfl, trivial, trivial⟩

end PureFn

/-- Split a Lean option and select the corresponding arm of a Sys match.
The original input equation justifies both the tag and the payload. -/
macro "sys_option " value:ident " using " arg:term : tactic => `(tactic|
  (cases ($value) <;> sys_wp <;>
     simp (config := {failIfUnchanged := false}) only
       [Program.matchOption, Program.wp, Expr.eval, Expr.someE, Expr.noneE, Env.push, ($arg)]
   all_goals first | refine Or.inl ⟨rfl, ?_⟩ | refine Or.inr ⟨rfl, ?_⟩
   all_goals try exact ⟨rfl, trivial, trivial⟩))

/-- Use a separately verified pure callee and substitute its model result.
Any remaining proof concerns the caller's continuation. -/
macro "sys_pure_call " fn:term " using " arg:term : tactic => `(tactic|
  (apply (($fn).spec $arg _).use
   · rfl
   rintro result after events ⟨resultEq, heapEq, eventsEq⟩
   subst result
   subst after
   subst events
   try exact ⟨rfl, rfl, rfl⟩))

end
end Sys
