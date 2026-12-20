module

public import MetaCompilation.Program
public import Nixpkgs.Codegen.Runtime

open Nix MetaCompilation
namespace Nixpkgs.Codegen
@[expose] public section

/-- Small typed language for a dynamic producer within a static template. -/
inductive Code : Type → Type → Type 1 where
  | arg : Code Γ Γ
  | letE : Code Γ A → Code A B → Code Γ B
  | prefer : Code Γ Output → String → Code Γ Output
  | reference : Code Γ Output → Option String → Code Γ BuildString
  | parts : Code Γ BuildString → Code Γ (List Fragment)
  | single : Code Γ Output → Option String → Code Γ (List Fragment)

def interpolate (o : Output) : Option String → BuildString
  | none => o
  | some n => o.ref n

theorem fragment_correct (o : Output) (n : Option String) :
    [fragment o n] = (interpolate o n).parts := by
  cases n with
  | none => rfl
  | some n =>
    simp only [fragment, interpolate, Output.ref]
    cases o.select? n <;> rfl

def Code.eval : Code Γ A → Γ → A
  | .arg, x => x
  | .letE e body, x => body.eval (e.eval x)
  | .prefer e n, x => let o := e.eval x; (o.select? n).getD o
  | .reference e n, x => interpolate (e.eval x) n
  | .parts e, x => (e.eval x).parts
  | .single e n, x => [fragment (e.eval x) n]

def language : Language where
  Code := Code
  eval := Code.eval
  arg := .arg
  eval_arg := by intros; rfl
  bind := Code.letE
  eval_bind := by intros; rfl

abbrev Producer := Program language Output Output

def prefer (name : String) : Producer where
  run := fun o => (o.select? name).getD o
  gen := fun e => Code.prefer e name
  correct := by intros; rfl

def reference (n : Option String) : Program language Output BuildString where
  run := fun o => interpolate o n
  gen := fun e => Code.reference e n
  correct := by intros; rfl

def parts : Program language BuildString (List Fragment) where
  run := BuildString.parts
  gen := Code.parts
  correct := by intros; rfl

/-- Eliminate the temporary string and the traversal of its singleton list.
An absent sibling still produces a missing-output context. -/
def fuseParts : Code Γ (List Fragment) → Code Γ (List Fragment)
  | .parts (.reference o n) => .single o n
  | other => other

theorem fuseParts_correct (e : Code Γ (List Fragment)) (x : Γ) :
    (fuseParts e).eval x = e.eval x := by
  unfold fuseParts
  split
  · exact fragment_correct _ _
  · rfl

def fuse : Pass language (List Fragment) := ⟨fuseParts, fuseParts_correct⟩

def specialize (producer : Producer) (n : Option String) : Code Output (List Fragment) :=
  ((producer.thenP (reference n)).thenP parts).compile fuse

theorem specialize_correct (producer : Producer) (n : Option String) (o : Output) :
    (specialize producer n).eval o = (interpolate (producer.run o) n).parts :=
  Program.compile_correct ((producer.thenP (reference n)).thenP parts) fuse o

end
end Nixpkgs.Codegen
