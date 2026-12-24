module

namespace MetaCompilation
@[expose] public section

/-- A typed target with a distinguished input. Each backend supplies its own syntax. -/
structure Language where
  Code : Type → Type → Type 1
  eval : Code Γ A → Γ → A
  arg : Code A A
  eval_arg : ∀ {A : Type} (x : A), eval arg x = x
  bind : Code Γ A → Code A B → Code Γ B
  eval_bind : ∀ {Γ A B : Type} (e : Code Γ A) (body : Code A B) (x : Γ),
    eval (bind e body) x = eval body (eval e x)

/-- A generator can consume any expression with the required result type.
Its proof relates symbolic composition to ordinary function composition. -/
structure Program (L : Language) (A B : Type) where
  run : A → B
  gen : ∀ {Γ : Type}, L.Code Γ A → L.Code Γ B
  correct : ∀ {Γ : Type} (e : L.Code Γ A) (x : Γ),
    L.eval (gen e) x = run (L.eval e x)

structure Pass (L : Language) (B : Type) where
  rewrite : ∀ {Γ : Type}, L.Code Γ B → L.Code Γ B
  sound : ∀ {Γ : Type} (e : L.Code Γ B) (x : Γ),
    L.eval (rewrite e) x = L.eval e x

variable {L : Language} {A B C D : Type}

def Pass.skip : Pass L B := ⟨fun e => e, fun _ _ => rfl⟩

def Pass.thenP (p q : Pass L B) : Pass L B where
  rewrite := fun e => q.rewrite (p.rewrite e)
  sound := by
    intro Γ e x
    rw [q.sound, p.sound]

namespace Program

def ident : Program L A A := ⟨id, fun e => e, fun _ _ => rfl⟩

def thenP (p : Program L A B) (q : Program L B C) : Program L A C where
  run := q.run ∘ p.run
  gen := fun e => q.gen (p.gen e)
  correct := by
    intro Γ e x
    rw [q.correct, p.correct]
    rfl

theorem assoc (p : Program L A B) (q : Program L B C) (r : Program L C D) :
    (p.thenP q).thenP r = p.thenP (q.thenP r) := rfl

theorem left_id (p : Program L A B) : ident.thenP p = p := rfl
theorem right_id (p : Program L A B) : p.thenP ident = p := rfl

def compile (p : Program L A B) (opt : Pass L B := .skip) : L.Code A B :=
  opt.rewrite (p.gen L.arg)

theorem compile_correct (p : Program L A B) (opt : Pass L B) (x : A) :
    L.eval (p.compile opt) x = p.run x := by
  unfold compile
  rw [opt.sound, p.correct, L.eval_arg]

/-- Optimize a subprogram in isolation and reinsert it using the target's binding form. -/
def region (p : Program L A B) (opt : Pass L B := .skip) : Program L A B where
  run := p.run
  gen := fun e => L.bind e (p.compile opt)
  correct := by
    intro Γ e x
    rw [L.eval_bind, compile_correct]

end Program

/-- An optimizer need only know how code is observed and which execution
configurations it supports. Contexts may be lists of object-language types,
and an observation can be an entire effectful computation. -/
structure IndexedLanguage (Ctx : Type u) (Ty : Type v) where
  Code : Ctx → Ty → Type w
  Inputs : Ctx → Type x
  Meaning : Ty → Type y
  eval : ∀ {Γ a}, Code Γ a → Inputs Γ → Meaning a
  Config : Type z
  supports : ∀ {Γ a}, Code Γ a → Config → Prop

structure IndexedPass (L : IndexedLanguage Ctx Ty) where
  rewrite : ∀ {Γ a}, L.Code Γ a → L.Code Γ a
  sound : ∀ {Γ a} (e : L.Code Γ a) ρ, L.eval (rewrite e) ρ = L.eval e ρ
  preserves : ∀ {Γ a} (e : L.Code Γ a) c, L.supports e c → L.supports (rewrite e) c

namespace IndexedPass
variable {S : IndexedLanguage Ctx Ty}

def skip : IndexedPass S := ⟨fun e => e, fun _ _ => rfl, fun _ _ => id⟩

def thenP (p q : IndexedPass S) : IndexedPass S where
  rewrite e := q.rewrite (p.rewrite e)
  sound e ρ := (q.sound _ ρ).trans (p.sound e ρ)
  preserves e c h := q.preserves _ c (p.preserves e c h)

theorem assoc (p q r : IndexedPass S) : (p.thenP q).thenP r = p.thenP (q.thenP r) := rfl
theorem left_id (p : IndexedPass S) : skip.thenP p = p := rfl
theorem right_id (p : IndexedPass S) : p.thenP skip = p := rfl

end IndexedPass
end
end MetaCompilation
