module

public import Sys.Program

/-! Verification conditions for the typed source language. Postconditions
can mention the history, since the next permitted reply can depend on it. -/
open MetaCompilation.Runtime

namespace Sys
@[expose] public section

abbrev Post (α : Type) := α → Heap → History → Prop

/-- Check every finite path allowed by the policy. Exhaustion is inconclusive. -/
def Trace.Valid (p : Policy) (Q : Post α) : {n : Nat} → Trace α n → History → Prop
  | _, .cut, _ => True
  | _, .fault _, _ => False
  | _, .done x h, hist => Q x h hist
  | _, .tau t, hist => t.Valid p Q hist
  | _, .ask q k, hist =>
    ∀ r, p.permits hist q r → (k r).Valid p Q (⟨q, r⟩ :: hist)

def Triple (x : Sys α) (p : Policy) (h : Heap) (hist : History) (Q : Post α) : Prop :=
  ∀ n, (x.observe n h).Valid p Q hist

theorem Trace.Valid.run {t : Trace α n} (ok : t.Valid p Q hist) (handler : p.Handler) :
    match t.run handler hist with
    | (_, none) => True
    | (_, some (.error _)) => False
    | (hist', some (.ok (x, h))) => Q x h hist' := by
  induction t generalizing hist with
  | cut | done | fault => exact ok
  | tau _ ih => exact ih ok
  | ask q k ih => exact ih _ (ok _ (handler hist q).property)

theorem Triple.safe {x : Sys α} (ok : x.Triple p h [] Q) : x.Safe p h := by
  intro handler n f e
  have valid := (ok n).run handler
  unfold run at e
  cases hr : (x.observe n h).run handler [] with
  | mk hist result =>
    rw [hr] at valid e
    change result = _ at e
    subst result
    exact valid

theorem Triple.post {x : Sys α} (ok : x.Triple p h [] Q) (handler : p.Handler)
    (e : x.run handler n h = (hist, some (.ok (a, h')))) : Q a h' hist := by
  have valid := (ok n).run handler
  unfold run at e
  rw [e] at valid
  exact valid

theorem Trace.Valid.bind {t : Trace α n} {k : α → Sys β}
    (ok : t.Valid p (fun a h hist => (k a).Triple p h hist Q) hist) :
    (t.bind k).Valid p Q hist := by
  induction t generalizing hist with
  | cut => trivial
  | done => exact ok _
  | fault => exact ok
  | tau _ ih => exact ih ok
  | ask q k ih => exact fun r hr => ih r (ok r hr)

theorem Triple.bind {x : Sys α} {k : α → Sys β}
    (ok : x.Triple p h hist (fun a h' hist' => (k a).Triple p h' hist' Q)) :
    (x >>= k).Triple p h hist Q := fun n => (ok n).bind

theorem triple_pure {a : α} (ok : Q a h hist) : (pure a : Sys α).Triple p h hist Q := by
  intro n
  cases n with
  | zero => trivial
  | succ => exact ok

theorem triple_atomic {f : Exec α} (e : f h = .ok (a, h')) (ok : Q a h' hist) :
    (atomic f).Triple p h hist Q := by
  intro n
  cases n <;> simp [atomic, e, Trace.Valid, ok]

theorem triple_ask {q : Request} {Q : Post q.Reply} (ok : ∀ r, p.permits hist q r → Q r h (⟨q, r⟩ :: hist)) :
    (ask q).Triple p h hist Q := by
  intro n
  cases n with
  | zero => trivial
  | succ n => exact fun r hr => triple_pure (ok r hr) n

theorem Trace.Valid.mono {t : Trace α n} {Q R : Post α} (ok : t.Valid p Q hist)
    (implies : ∀ a h hist, Q a h hist → R a h hist) : t.Valid p R hist := by
  induction t generalizing hist with
  | cut => trivial
  | fault => exact ok
  | done => exact implies _ _ _ ok
  | tau _ ih => exact ih ok
  | ask q k ih => exact fun r hr => ih r (ok r hr)

theorem Triple.mono {x : Sys α} (ok : x.Triple p h hist Q)
    (implies : ∀ a h' hist', Q a h' hist' → R a h' hist') : x.Triple p h hist R :=
  fun n => (ok n).mono implies

/-- A function specification is valid under arbitrary incoming histories.
The postcondition can express a frame, a returned resource or a new event. -/
structure Contract (code : Program Γ t) (p : Policy) where
  pre : Env Γ → Heap → History → Prop
  post : Env Γ → Heap → History → Post (Value t)
  correct : ∀ ρ h hist, pre ρ h hist → (code.denote ρ).Triple p h hist (post ρ h hist)

theorem Contract.use (spec : Contract code p) (pre : spec.pre ρ h hist)
    (next : ∀ x h' hist', spec.post ρ h hist x h' hist' → Q x h' hist') :
    (code.denote ρ).Triple p h hist Q :=
  (spec.correct ρ h hist pre).mono next

/-- Hide input snapshots at the ABI while retaining the exact relation
between the initial heap, return value and final heap. -/
def Contract.snapshots {code : Program Γ a} (spec : α → Contract code p) : Contract code p where
  pre := fun ρ h hist => ∃ x, (spec x).pre ρ h hist
  post := fun ρ h hist y h' hist' =>
    ∃ x, (spec x).pre ρ h hist ∧ (spec x).post ρ h hist y h' hist'
  correct := by
    rintro ρ h hist ⟨x, pre⟩
    exact ((spec x).correct ρ h hist pre).mono fun _ _ _ post => ⟨x, pre, post⟩

/-- A loop invariant relates the next index, carried value, heap and
history. The remaining iteration count decreases at every step. -/
structure LoopVC (body : Nat → α → Sys α) (p : Policy) (n : Nat) (x : α)
    (h : Heap) (hist : History) (Q : Post α) (inv : Nat → Post α) : Prop where
  init : inv 0 x h hist
  step : ∀ i, i < n → ∀ a heap events, inv i a heap events →
    (body i a).Triple p heap events (inv (i + 1))
  exit : ∀ a heap events, inv n a heap events → Q a heap events

theorem LoopVC.sound (vc : LoopVC body p n x h hist Q inv) :
    (foldFrom body n 0 x).Triple p h hist Q := by
  suffices loop : ∀ remaining i, i + remaining = n → ∀ a heap events, inv i a heap events →
      (foldFrom body remaining i a).Triple p heap events Q from
    loop n 0 (by simp) x h hist vc.init
  intro remaining
  induction remaining with
  | zero =>
    intro i len a heap events hi
    simp only [Nat.add_zero] at len
    subst i
    exact triple_pure (vc.exit a heap events hi)
  | succ rest ih =>
    intro i len a heap events hi
    rw [foldFrom]
    apply Triple.bind
    apply (vc.step i (by omega) a heap events hi).mono
    exact ih (i + 1) (by omega)

/-- Each successful primitive must establish the continuation's precondition.
Allocation must work for every permitted reply, including refusal. -/
def Program.wp (p : Policy) (ρ : Env Γ) (h : Heap) (hist : History)
    (code : Program Γ t δ) (Q : Post (Value t)) (self : RecMeaning δ := by exact ()) : Prop :=
  match code with
  | .ret x => Q (x.eval ρ) h hist
  | .bind action next => action.wp p ρ h hist (fun x h' hist' =>
    next.wp p (Env.push ρ x) h' hist' Q self) self
  | .call callee args => (callee.denote (args.eval ρ)).Triple p h hist Q
  | .selfCall args => (self (args.eval ρ)).Triple p h hist Q
  | .recursive depth body args =>
    (recursiveMeaning (fun recCall env => body.denote env recCall) depth (args.eval ρ)).Triple p h hist Q
  | .fold count init body =>
    ∃ inv, LoopVC (fun i x => body.denote (Env.iter ρ i x) self) p (count.eval ρ).toNat
      (init.eval ρ) h hist Q inv
  | .switch tag l r =>
    (tag.eval ρ = 0 ∧ l.wp p ρ h hist Q self) ∨ (tag.eval ρ = 1 ∧ r.wp p ρ h hist Q self)
  | .branch test yes no =>
    (test.eval ρ = true → yes.wp p ρ h hist Q self) ∧ (test.eval ρ = false → no.wp p ρ h hist Q self)
  | .length s => ∃ x h', (s.eval ρ).length h = .ok (x, h') ∧ Q x h' hist
  | .get s i => ∃ x h', (s.eval ρ).load (i.eval ρ) h = .ok (x, h') ∧
    Q (UInt32.ofBitVec x) h' hist
  | .set s i x => ∃ h', (s.eval ρ).store (i.eval ρ) (x.eval ρ) h = .ok ((), h') ∧
    Q () h' hist
  | .borrow _ s i n => ∃ x h', (s.eval ρ).full.sub (i.eval ρ) (n.eval ρ) h = .ok (x, h') ∧ Q x h' hist
  | .reborrow _ w i n => ∃ x h', (w.eval ρ).sub (i.eval ρ) (n.eval ρ) h = .ok (x, h') ∧ Q x h' hist
  | .width w => ∃ x h', (w.eval ρ).width h = .ok (x, h') ∧ Q x h' hist
  | .peek w i => ∃ x h', (w.eval ρ).load (i.eval ρ) h = .ok (x, h') ∧
    Q (UInt32.ofBitVec x) h' hist
  | .poke w i x => ∃ h', (w.eval ρ).store (i.eval ρ) (x.eval ρ) h = .ok ((), h') ∧ Q () h' hist
  | .alloc => ∀ ok : Bool, p.permits hist (.allocate 1) ok →
    ok = true ∧ Q ⟨⟨h.size⟩⟩ (h.push (some ⟨1, true, fun _ => none⟩)) (⟨.allocate 1, ok⟩ :: hist)
  | .attempt n yes no =>
    let count := n.eval ρ
    ∀ reply : Bool, p.permits hist (.allocate count) reply →
      let events := ⟨.allocate count, reply⟩ :: hist
      if reply then
        yes.wp p (Env.push (t := .slice) ρ ⟨⟨h.size⟩, count⟩) (h.push (some ⟨count, true, fun _ => none⟩)) events Q self
      else no.wp p ρ h events Q self
  | .allocSlice n => ∀ ok : Bool, p.permits hist (.allocate (n.eval ρ)) ok →
    ok = true ∧ Q ⟨⟨h.size⟩, n.eval ρ⟩ (h.push (some ⟨n.eval ρ, true, fun _ => none⟩))
      (⟨.allocate (n.eval ρ), ok⟩ :: hist)
  | .release s => ∃ h', Heap.dealloc (s.eval ρ).size (s.eval ρ).base h = .ok ((), h') ∧ Q () h' hist
  | .rmw kind s i arg => ∃ x h', (s.eval ρ).rmw kind (i.eval ρ) (arg.eval ρ) h = .ok (x, h') ∧ Q x h' hist
  | .dot4 args => ∃ x h', Sys.dot4 (args.eval ρ) h = .ok (x, h') ∧ Q x h' hist
  | .foreign decl x y =>
    let a := x.eval ρ
    let b := y.eval ρ
    let req := Request.foreign decl.symbol a b
    ∀ reply : UInt32, p.permits hist req reply →
      decl.model a b = some reply ∧ Q reply h (⟨req, reply⟩ :: hist)
  | .check expected test => test.eval ρ = expected ∧ Q () h hist
  | .intDiv (k := k) rem x y =>
    y.eval ρ ≠ 0 ∧ ¬ k.divOverflow (x.eval ρ) (y.eval ρ) ∧ Q (k.divResult rem (x.eval ρ) (y.eval ρ)) h hist
  | .checkedRem x y => y.eval ρ ≠ 0 ∧ Q (x.eval ρ % y.eval ρ) h hist
  | .checkedDiv x y => y.eval ρ ≠ 0 ∧ Q (x.eval ρ / y.eval ρ) h hist

private theorem Program.wp_consequence (code : Program Γ t δ) {self : RecMeaning δ} (p : Policy) (ρ : Env Γ) (h : Heap)
    (hist : History) (Q : Post (Value t)) (ok : code.wp p ρ h hist Q self) :
    ∀ R : Post (Value t), (∀ a h' hist', Q a h' hist' → R a h' hist') → (code.denote ρ self).Triple p h hist R := by
  induction code generalizing h hist <;> intro R implies
  case ret => exact triple_pure (implies _ _ _ ok)
  case bind action next ih₁ ih₂ =>
    apply Triple.bind
    apply ih₁ (self := self) ρ h hist _ ok
    intro a h' hist' pre
    exact ih₂ _ h' hist' _ pre R implies
  case call | selfCall | recursive =>
    rw [denote]
    exact Triple.mono ok implies
  case fold count init body _ =>
    rw [denote]
    obtain ⟨inv, vc⟩ := ok
    exact vc.sound.mono implies
  case switch tag l r il ir =>
    rw [denote]
    rcases ok with ⟨zero, good⟩ | ⟨one, good⟩
    · rw [ite_eq_left zero]
      exact il _ _ _ _ good _ implies
    · simp only [one, show (1 : UInt32) ≠ 0 by decide, ite_false, ite_true]
      exact ir _ _ _ _ good _ implies
  case branch test yes no iy ino =>
    rw [denote]
    cases e : test.eval ρ with
    | true => exact iy ρ h hist Q (ok.1 e) R implies
    | false => exact ino ρ h hist Q (ok.2 e) R implies
  case rmw | dot4 | length | width | borrow | reborrow =>
    obtain ⟨x, h', e, post⟩ := ok
    exact triple_atomic e (implies _ _ _ post)
  case get | peek =>
    obtain ⟨x, h', e, post⟩ := ok
    exact Triple.bind (triple_atomic e (triple_pure (implies _ _ _ post)))
  case set | poke =>
    obtain ⟨h', e, post⟩ := ok
    exact triple_atomic e (implies _ _ _ post)
  case attempt n yes no iy ino =>
    rw [denote]
    apply Triple.bind
    apply triple_ask
    intro reply permit
    specialize ok reply permit
    cases reply
    · exact ino _ _ _ _ ok _ implies
    · exact Triple.bind (triple_atomic rfl (iy _ _ _ _ ok _ implies))
  case alloc | allocSlice =>
    apply Triple.bind
    apply triple_ask
    intro r hr
    obtain ⟨rfl, post⟩ := ok r hr
    simp only [ite_true]
    exact Triple.bind (triple_atomic rfl (triple_pure (implies _ _ _ post)))
  case release s =>
    obtain ⟨h', e, post⟩ := ok
    exact triple_atomic e (implies _ _ _ post)
  case foreign decl x y =>
    rw [denote, Foreign.invoke]
    apply Triple.bind
    apply triple_ask
    intro reply permitted
    obtain ⟨agree, post⟩ := ok reply permitted
    rw [ite_eq_left agree]
    exact triple_pure (implies _ _ _ post)
  case check expected test =>
    rw [denote, Sys.check, ite_eq_left ok.1]
    exact triple_pure (implies _ _ _ ok.2)
  case intDiv rem x y =>
    obtain ⟨nz, fits, post⟩ := ok
    simp only [denote, checkedIntDiv, ite_eq_right nz, ite_eq_right fits]
    exact triple_pure (implies _ _ _ post)
  case checkedRem x y =>
    obtain ⟨nz, post⟩ := ok
    simp only [denote, Sys.checkedRem, ite_eq_right nz]
    exact triple_pure (implies _ _ _ post)
  case checkedDiv x y =>
    obtain ⟨nz, post⟩ := ok
    simp only [denote, Sys.checkedDiv, ite_eq_right nz]
    exact triple_pure (implies _ _ _ post)

theorem Program.wp_sound (code : Program Γ t δ) {self : RecMeaning δ} (p : Policy) (ρ : Env Γ) (h : Heap)
    (hist : History) (Q : Post (Value t)) (ok : code.wp p ρ h hist Q self) :
    (code.denote ρ self).Triple p h hist Q :=
  code.wp_consequence p ρ h hist Q ok Q fun _ _ _ => id

/-- A certificate is indexed by a source contract and a policy. The proof
may be obtained by verification conditions or directly from the semantics. -/
structure Certified (Γ : List Ty) (t : Ty) (p : Policy)
    (P : Env Γ → Heap → Prop) (Q : Env Γ → Heap → Post (Value t)) where
  program : Program Γ t
  correct : ∀ ρ h, P ρ h → (program.denote ρ).Triple p h [] (Q ρ h)

def Contract.certify {code : Program Γ t} (spec : Contract code p) :
    Certified Γ t p (fun ρ h => spec.pre ρ h []) (fun ρ h => spec.post ρ h []) :=
  ⟨code, fun ρ h => spec.correct ρ h []⟩

macro "sys_wp" : tactic => `(tactic|
  (apply Program.wp_sound
   simp (config := {failIfUnchanged := false}) [Program.wp, Program.read, Program.write, Program.free,
     Expr.eval, Env.iter, Env.push]))

end
end Sys
