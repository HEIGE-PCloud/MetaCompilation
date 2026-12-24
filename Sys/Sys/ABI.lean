module
public import Sys.Eval
public import MetaCompilation.Runtime.IndexWidth

open MetaCompilation.Runtime

namespace Sys
@[expose] public section

/-- The signed target index must represent the entire byte extent. This
is the same bound used by the memref semantics for a contiguous vector. -/
def Fits (t : IndexWidth) : {a : Ty} → Value a → Prop
  | .prod a b, x => Fits t (a := a) x.1 ∧ Fits t (a := b) x.2
  | .window _, w => 4 * w.source.size.toNat < t.limit
  | .slice, s => 4 * s.size.toNat < t.limit
  | .int _, _ | .u32, _ | .bool, _ | .unit, _ | .cell, _ => True

def Env.Fits (t : IndexWidth) (ρ : Env Γ) : Prop :=
  ∀ {a} (i : Var Γ a), Sys.Fits t (a := a) (ρ i)

theorem Fits.all64 (a : Ty) (x : Value a) : Fits .p64 (a := a) x := by
  induction a with
  | slice =>
    simp only [Sys.Fits, IndexWidth.limit, IndexWidth.bits]
    have := x.size.toNat_lt
    omega
  | window =>
    simp only [Sys.Fits, IndexWidth.limit, IndexWidth.bits]
    have := x.source.size.toNat_lt
    omega
  | prod _ _ left right => exact ⟨left x.1, right x.2⟩
  | _ => trivial

theorem Env.fits64 (ρ : Env Γ) : Env.Fits .p64 ρ :=
  fun i => Sys.Fits.all64 _ (ρ i)

theorem Env.Fits.push (ctx : Env.Fits t ρ) (fit : Sys.Fits t (a := a) x) :
    Env.Fits t (Env.push (t := a) ρ x) := by
  intro b i
  cases i with
  | here => exact fit
  | there j => exact ctx j

theorem Args.fits (args : Args Γ I) (ctx : Env.Fits t ρ) : Env.Fits t (args.eval ρ) := by
  induction args with
  | nil => intro a i; cases i
  | cons v rest ih => exact Env.Fits.push ih (ctx v)

theorem Expr.fits (e : Expr Γ a) (ctx : Env.Fits t ρ) : Fits t (a := a) (e.eval ρ) := by
  induction e with
  | pair _ _ left right => exact ⟨left, right⟩
  | fst _ ih => exact ih.1
  | snd _ ih => exact ih.2
  | var v => exact ctx v
  | singleton => change 4 * (1 : UInt32).toNat < t.limit; cases t <;> decide
  | _ => trivial

theorem Env.Fits.iter (ctx : Env.Fits t ρ) (i : Nat) (fit : Sys.Fits t (a := a) x) :
    Env.Fits t (Env.iter (a := a) ρ i x) :=
  Env.Fits.push (a := .u32) (x := UInt32.ofNat i) (Env.Fits.push ctx fit) trivial

theorem evalUntil_fits {stop : Value a → Bool} {body : Nat → Value a → Heap → History → Result (Value a)}
    (step : ∀ i x h hist y h' hist', Fits t (a := a) x →
      body i x h hist = (hist', .ok (y, h')) → Fits t (a := a) y)
    (init : Fits t (a := a) x) (ok : evalUntil stop body n i x h hist = (hist', .ok (y, h'))) :
    Fits t (a := a) y := by
  induction n generalizing i x h hist with
  | zero => rw [evalUntil] at ok; cases ok; exact init
  | succ n ih =>
    rw [evalUntil] at ok
    split at ok
    · cases ok; exact init
    cases e : body i x h hist with
    | mk mid result =>
      rw [e] at ok
      rcases result with f | ⟨z, heap⟩
      · cases ok
      exact ih (step i x h hist z heap mid init e) ok

/-- The runtime guarantees requests within the target byte limit and
refuses larger requests. This is an explicit assumption about allocation. -/
def allocator (t : IndexWidth) : Policy where
  permits _ q := match q with
    | .allocate n => fun ok => ok = decide (4 * n.toNat < t.limit)
    | .foreign .. => fun _ => True
    | .call .. => fun _ => True
  fallback _ q := match q with
    | .allocate n => ⟨decide (4 * n.toNat < t.limit), rfl⟩
    | .foreign .. => ⟨0, trivial⟩
    | .call _ _ before => ⟨.ok (0, before), trivial⟩

def AllocFits (p : Policy) (t : IndexWidth) : Prop :=
  ∀ hist n, p.permits hist (.allocate n) true → 4 * n.toNat < t.limit

theorem library_fits {p : Policy} {t : IndexWidth} (lib : Library) (ok : AllocFits p t) :
    AllocFits (p.withLibrary lib) t := ok

theorem allocator_fits (t : IndexWidth) : AllocFits (allocator t) t := by
  intro hist n ok
  exact of_decide_eq_true (Eq.symm ok)

theorem allocFits64 (p : Policy) : AllocFits p .p64 := by
  intro hist n _
  simp only [IndexWidth.limit, IndexWidth.bits]
  have := n.toNat_lt
  omega

/-- A native fallible allocation may return null for any size. It can
succeed only when the signed byte extent is representable. -/
def fallibleAllocator (t : IndexWidth) : Policy where
  permits _ q := match q with
    | .allocate n => fun ok => ok = true → 4 * n.toNat < t.limit
    | .foreign .. => fun _ => True
    | .call .. => fun _ => True
  fallback _ q := match q with
    | .allocate _ => ⟨false, by simp⟩
    | .foreign .. => ⟨0, trivial⟩
    | .call _ _ before => ⟨.ok (0, before), trivial⟩

def AcceptsAllocation (p : Policy) (t : IndexWidth) : Prop :=
  ∀ hist (n : UInt32) r, (r = true → 4 * n.toNat < t.limit) → p.permits hist (.allocate n) r

theorem library_accepts (lib : Library) (ok : AcceptsAllocation p t) :
    AcceptsAllocation (p.withLibrary lib) t := ok

theorem fallible_fits (t : IndexWidth) : AllocFits (fallibleAllocator t) t :=
  fun _ _ permit => permit rfl

theorem fallible_accepts (t : IndexWidth) : AcceptsAllocation (fallibleAllocator t) t :=
  fun _ _ _ permit => permit

theorem unrestricted_accepts (t : IndexWidth) : AcceptsAllocation Policy.unrestricted t :=
  fun _ _ _ _ => trivial

def Program.attempts : Program Γ a δ → Bool
  | .bind x y | .switch _ x y | .branch _ x y => x.attempts || y.attempts
  | .recursive _ f _ | .call f _ | .fold _ _ f => f.attempts
  | .attempt .. => true
  | _ => false

/-- Only programs with a dynamic allocation need a limit on grants.
Fixed-size cells are representable under every policy. -/
def Program.Supported (p : Policy) (t : IndexWidth) : Program Γ a δ → Prop
  | .bind x y => x.Supported p t ∧ y.Supported p t
  | .switch _ x y | .branch _ x y => x.Supported p t ∧ y.Supported p t
  | .recursive _ f _ | .call f _ => f.Supported p t
  | .fold _ _ body => body.Supported p t
  | .allocSlice _ => AllocFits p t
  | .attempt _ yes no => (AllocFits p t ∧ AcceptsAllocation p t) ∧ yes.Supported p t ∧ no.Supported p t
  | _ => True

theorem Program.supported (code : Program Γ a δ) (ok : AllocFits p t)
    (allow : code.attempts = true → AcceptsAllocation p t := by intro h; contradiction) :
    code.Supported p t := by
  induction code <;> simp_all only [Supported, attempts, Bool.or_eq_true, and_self] <;> grind

theorem Window.sub_ok {w dst : Window} {i n : UInt32} {h after : Heap} :
    w.sub i n h = .ok (dst, after) ↔
    ∃ b, Heap.lookup h w.source.base w.source.size = .ok b ∧
      ∃ bound : i.toNat + n.toNat ≤ w.count.toNat, dst = w.cut i n bound ∧ after = h := by
  cases e : Heap.lookup h w.source.base w.source.size with
  | error => simp [sub, e, Bind.bind, Except.bind]
  | ok =>
    by_cases bound : i.toNat + n.toNat ≤ w.count.toNat
    · simp [sub, e, bound, Bind.bind, Except.bind, Pure.pure, Except.pure, eq_comm]
    · simp [sub, e, bound, Bind.bind, Except.bind]

def RunFits (t : IndexWidth) (f : RecRun Γ a) : Prop :=
  ∀ ρ h hist x h' hist', Env.Fits t ρ → f ρ h hist = (hist', .ok (x, h')) → Fits t (a := a) x

def RecFits (t : IndexWidth) : {δ : RecScope} → RecEval δ → Prop
  | none, _ => True
  | some _, f => RunFits t f

theorem Program.fits (code : Program Γ a δ) {p : Policy} {handler : p.Handler}
    {exec : RecEval δ} (calls : RecFits t (δ := δ) exec)
    (support : code.Supported p t) (ctx : Env.Fits t ρ) (ok : code.eval handler ρ h hist exec = (hist', .ok (x, h'))) :
    Fits t (a := a) x := by
  induction code generalizing h hist h' hist' with
  | ret e =>
    rw [eval] at ok
    cases ok
    exact e.fits ctx
  | bind action body ia ib =>
    rw [eval] at ok
    cases ea : action.eval handler ρ h hist exec with
    | mk mid r =>
      rw [ea] at ok
      rcases r with f | ⟨a, heap⟩
      · cases ok
      exact ib calls support.2 (Env.Fits.push ctx (ia calls support.1 ctx ea)) ok
  | call callee args ih => exact ih (exec := ()) trivial support (args.fits ctx) ok
  | selfCall args => exact calls _ _ _ _ _ _ (args.fits ctx) ok
  | recursive depth body args ih =>
    suffices RunFits t (recursiveEval (fun call env heap events =>
        body.eval handler env heap events call) depth) from this _ _ _ _ _ _ (args.fits ctx) ok
    clear ok
    induction depth with
    | zero => intro _ _ _ _ _ _ _ bad; cases bad
    | succ n hyp =>
      intro ρ h hist x h' hist' fit run
      exact ih (hyp support) support fit run
  | fold count init body ih =>
    rw [eval] at ok
    apply evalUntil_fits _ (init.fits ctx) ok
    intro i x h hist y h' hist' fit run
    exact ih calls support (Env.Fits.iter ctx i fit) run
  | switch tag l r il ir =>
    rw [eval] at ok
    split at ok
    · exact il calls support.1 ctx ok
    split at ok
    · exact ir calls support.2 ctx ok
    · cases ok
  | branch test yes no iy ino =>
    rw [eval] at ok
    split at ok
    · exact iy calls support.1 ctx ok
    · exact ino calls support.2 ctx ok
  | borrow m s i n =>
    rw [eval, Prod.mk.injEq] at ok
    obtain ⟨_, _, _, rfl, _⟩ := Window.sub_ok.mp ok.2
    exact s.fits ctx
  | reborrow m w i n =>
    rw [eval, Prod.mk.injEq] at ok
    obtain ⟨_, _, _, rfl, _⟩ := Window.sub_ok.mp ok.2
    exact w.fits ctx
  | attempt n yes no iy ino =>
    simp only [eval] at ok
    split at ok
    · rename_i grant
      have permit := (handler hist (.allocate (n.eval ρ))).property
      rw [grant] at permit
      exact iy calls support.2.1 (Env.Fits.push (a := .slice) (x := ⟨⟨h.size⟩, n.eval ρ⟩)
        ctx (support.1.1 hist _ permit)) ok
    · exact ino calls support.2.2 ctx ok
  | allocSlice n =>
    simp only [eval] at ok
    split at ok
    · rename_i grant
      cases ok
      have permit := (handler hist (.allocate (n.eval ρ))).property
      rw [grant] at permit
      exact support hist (n.eval ρ) permit
    · cases ok
  | _ => trivial

end
end Sys
