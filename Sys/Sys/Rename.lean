module
public import Sys.Pass

/-! A partial renaming fails on any use of a removed variable, including
uses as call arguments and free variables in a nested fold. -/
open MetaCompilation.Runtime

namespace Sys
@[expose] public section

abbrev Renaming (Γ Δ : List Ty) := ∀ {t}, Var Γ t → Option (Var Δ t)

def Renaming.lift (σ : Renaming Γ Δ) : Renaming (a :: Γ) (a :: Δ)
  | _, .here => some .here
  | _, .there v => (σ v).map Var.there

def Renaming.Rel (σ : Renaming Γ Δ) (ρ : Env Γ) (η : Env Δ) :=
  ∀ {t} (v : Var Γ t) w, σ v = some w → η w = ρ v

theorem Renaming.Rel.lift {σ : Renaming Γ Δ} {ρ : Env Γ} {η : Env Δ}
    (h : σ.Rel ρ η) (x : Value a) : Renaming.Rel (Renaming.lift σ) (ρ.push x) (η.push x) := by
  intro t v w eq
  cases v with
  | here => cases eq; rfl
  | there v =>
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact h v w hw

def Expr.remap (σ : Renaming Γ Δ) : Expr Γ t → Option (Expr Δ t)
  | .var v => do return .var (← σ v)
  | .const x => some (.const x)
  | .unit => some (.unit)
  | .bool b => some (.bool b)
  | .pair x y => do return .pair (← x.remap σ) (← y.remap σ)
  | .fst p => do return .fst (← p.remap σ)
  | .snd p => do return .snd (← p.remap σ)
  | .singleton c => do return .singleton (← c.remap σ)
  | .integer k x => some (.integer k x)
  | .logic op x y => do return .logic op (← x.remap σ) (← y.remap σ)
  | .negate x => do return .negate (← x.remap σ)
  | .intOp op x y => do return .intOp op (← x.remap σ) (← y.remap σ)
  | .intShift left x y => do return .intShift left (← x.remap σ) (← y.remap σ)
  | .intCmp equal x y => do return .intCmp equal (← x.remap σ) (← y.remap σ)
  | .intCast dest x => do return .intCast dest (← x.remap σ)
  | .fromWord dest x => do return .fromWord dest (← x.remap σ)
  | .toWord x => do return .toWord (← x.remap σ)
  | .shl x y => do return .shl (← x.remap σ) (← y.remap σ)
  | .shr x y => do return .shr (← x.remap σ) (← y.remap σ)
  | .band x y => do return .band (← x.remap σ) (← y.remap σ)
  | .bor x y => do return .bor (← x.remap σ) (← y.remap σ)
  | .bxor x y => do return .bxor (← x.remap σ) (← y.remap σ)
  | .sub x y => do return .sub (← x.remap σ) (← y.remap σ)
  | .eq x y => do return .eq (← x.remap σ) (← y.remap σ)
  | .lt x y => do return .lt (← x.remap σ) (← y.remap σ)
  | .add x y => do return .add (← x.remap σ) (← y.remap σ)
  | .mul x y => do return .mul (← x.remap σ) (← y.remap σ)

theorem Expr.remap_eval {ρ : Env Γ} {η : Env Δ} {σ : Renaming Γ Δ}
    (h : σ.Rel ρ η) {x : Expr Γ a} {y : Expr Δ a} (ok : x.remap σ = some y) :
    y.eval η = x.eval ρ := by
  induction x <;>
    simp only [remap, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  all_goals
    repeat' obtain ⟨_, _, ok⟩ := ok
    subst_vars
    simp only [eval] <;> first | rfl | exact h _ _ (by assumption) | (congr 1 <;> first | solve_by_elim | congr 1 <;> solve_by_elim)

def Args.remap (σ : Renaming Γ Δ) : Args Γ t → Option (Args Δ t)
  | .nil => some (.nil)
  | .cons v rest => do return .cons (← σ v) (← rest.remap σ)

theorem Args.remap_eval {ρ : Env Γ} {η : Env Δ} {σ : Renaming Γ Δ}
    (h : σ.Rel ρ η) {x : Args Γ a} {y : Args Δ a} (ok : x.remap σ = some y) :
    @Args.eval _ _ η y = @Args.eval _ _ ρ x := by
  induction x with
  | nil => cases ok; rfl
  | cons v rest ih =>
    simp only [remap, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨w, hw, r, hr, rfl⟩ := ok
    simp only [eval, h v w hw, ih hr]

def Program.remap (σ : Renaming Γ Δ) : Program Γ t δ → Option (Program Δ t δ)
  | .ret x => do return .ret (← x.remap σ)
  | .bind action next => do return .bind (← action.remap σ) (← next.remap σ.lift)
  | .selfCall args => do return .selfCall (← args.remap σ)
  | .recursive depth body args => do return .recursive depth body (← args.remap σ)
  | .call callee args => do return .call callee (← args.remap σ)
  | .fold count init body => do return .fold (← count.remap σ) (← init.remap σ) (← body.remap (Renaming.lift (Renaming.lift σ)))
  | .switch tag left right => do return .switch (← tag.remap σ) (← left.remap σ) (← right.remap σ)
  | .attempt n yes no => do return .attempt (← n.remap σ) (← yes.remap σ.lift) (← no.remap σ)
  | .branch test yes no => do return .branch (← test.remap σ) (← yes.remap σ) (← no.remap σ)
  | .length s => do return .length (← s.remap σ)
  | .get s i => do return .get (← s.remap σ) (← i.remap σ)
  | .set s i x => do return .set (← s.remap σ) (← i.remap σ) (← x.remap σ)
  | .borrow writable s i n => do return .borrow writable (← s.remap σ) (← i.remap σ) (← n.remap σ)
  | .reborrow shared w i n => do return .reborrow shared (← w.remap σ) (← i.remap σ) (← n.remap σ)
  | .width w => do return .width (← w.remap σ)
  | .peek w i => do return .peek (← w.remap σ) (← i.remap σ)
  | .poke w i x => do return .poke (← w.remap σ) (← i.remap σ) (← x.remap σ)
  | .alloc => some (.alloc)
  | .allocSlice n => do return .allocSlice (← n.remap σ)
  | .release s => do return .release (← s.remap σ)
  | .rmw kind s i x => do return .rmw kind (← s.remap σ) (← i.remap σ) (← x.remap σ)
  | .dot4 args => do return .dot4 (← args.remap σ)
  | .foreign decl x y => do return .foreign decl (← x.remap σ) (← y.remap σ)
  | .check expected test => do return .check expected (← test.remap σ)
  | .intDiv rem x y => do return .intDiv rem (← x.remap σ) (← y.remap σ)
  | .checkedRem x y => do return .checkedRem (← x.remap σ) (← y.remap σ)
  | .checkedDiv x y => do return .checkedDiv (← x.remap σ) (← y.remap σ)

theorem Program.remap_supported {σ : Renaming Γ Δ} {x : Program Γ a δ} {y : Program Δ a δ}
    (ok : x.remap σ = some y) : x.Supported p t → y.Supported p t := by
  induction x generalizing Δ <;>
    simp only [remap, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  all_goals
    repeat' obtain ⟨_, _, ok⟩ := ok
    subst_vars
    simp only [Supported] <;> try exact id
  case bind =>
    rename_i ih ik _ ha _ hb
    exact fun h => ⟨ih ha h.1, ik hb h.2⟩
  case fold =>
    rename_i ih _ _ _ _ _ hb
    exact ih hb
  case attempt =>
    rename_i ih ik _ _ _ ha _ hb
    exact fun h => ⟨h.1, ih ha h.2.1, ik hb h.2.2⟩
  case branch | switch =>
    rename_i ih ik _ _ _ ha _ hb
    exact fun h => ⟨ih ha h.1, ik hb h.2⟩

theorem Program.remap_denote {self : RecMeaning δ} {σ : Renaming Γ Δ} {ρ : Env Γ} {η : Env Δ}
    (h : σ.Rel ρ η) {x : Program Γ a δ} {y : Program Δ a δ} (ok : x.remap σ = some y) :
    y.denote η self = x.denote ρ self := by
  induction x generalizing Δ <;>
    simp only [remap, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  all_goals
    repeat' obtain ⟨_, _, ok⟩ := ok
    subst_vars
    simp only [denote]
    repeat' rw [Expr.remap_eval h (by assumption)]
  case bind =>
    rename_i ih ik _ ha _ hb
    rw [ih h ha]
    exact congrArg (fun k => _ >>= k) (funext fun x => ik (h.lift x) hb)
  case call | recursive | selfCall | dot4 =>
    rename_i _ ha
    rw [Args.remap_eval h ha]
  case fold =>
    rename_i ih _ _ _ _ _ hb
    congr 1
    funext i x
    exact ih (Renaming.Rel.lift (a := .u32) (h.lift x) (UInt32.ofNat i)) hb
  case branch | switch =>
    rename_i ih ik _ _ _ ha _ hb
    rw [ih h ha, ik h hb]
  case attempt =>
    rename_i ih ik _ _ _ ha _ hb
    rw [ik h hb]
    congr 1
    funext r
    split
    · congr 1
      funext base
      exact ih (h.lift _) ha
    · rfl


end
end Sys
