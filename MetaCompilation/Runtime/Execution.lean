module

public import MetaCompilation.Runtime.Basic

/-! Finite observations of possibly infinite executions. The current machine is
deterministic. A step must produce a successor or an explicit outcome, so
there is no third, silently stuck case. -/
namespace MetaCompilation.Runtime
@[expose] public section

abbrev Outcome := Except Fault (Word × Heap)

inductive Step (σ : Type) where
  | next (state : σ)
  | stop (outcome : Outcome)

structure Machine (σ : Type) where
  step : σ → Step σ

namespace Machine
variable (m : Machine σ)

/-- A finite execution ending in a return or a fault. -/
inductive Finishes : σ → Outcome → Prop where
  | stop : m.step s = .stop r → Finishes s r
  | next : m.step s = .next t → Finishes t r → Finishes s r

/-- One unit of fuel per instruction, including the final return.
`none` says only that the budget was exhausted. -/
def run : Nat → σ → Option Outcome
  | 0, _ => none
  | n + 1, s =>
    match m.step s with
    | .stop r => some r
    | .next t => run n t

theorem run_sound {fuel : Nat} {s : σ} {r : Outcome} (h : m.run fuel s = some r) :
    m.Finishes s r := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ n ih =>
    simp only [run] at h
    split at h
    · cases h; exact .stop ‹_›
    · exact .next ‹_› (ih h)

theorem finishes_iff {s : σ} {r : Outcome} :
    m.Finishes s r ↔ ∃ fuel, m.run fuel s = some r := by
  constructor
  · intro h
    induction h with
    | stop e => exact ⟨1, by simp [run, e]⟩
    | next e _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simp [run, e, hn]⟩
  · rintro ⟨n, hn⟩
    exact m.run_sound hn

theorem run_mono {s : σ} {r : Outcome} {n : Nat} (h : m.run n s = some r) (extra : Nat) :
    m.run (n + extra) s = some r := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [Nat.succ_add, run]
    rw [run] at h
    cases e : m.step s <;> simp [e] at h ⊢
    · exact ih h
    · exact h

theorem deterministic {s : σ} {x y : Outcome} (hx : m.Finishes s x) (hy : m.Finishes s y) :
    x = y := by
  obtain ⟨a, ha⟩ := m.finishes_iff.mp hx
  obtain ⟨b, hb⟩ := m.finishes_iff.mp hy
  exact Option.some.inj ((m.run_mono ha b).symm.trans (Nat.add_comm b a ▸ m.run_mono hb a))

/-- No finite prefix ends in a fault. This permits divergence. -/
def Safe (s : σ) : Prop := ∀ f, ¬ m.Finishes s (.error f)

/-- Termination here means a normal return. -/
def Terminates (s : σ) : Prop := ∃ x h, m.Finishes s (.ok (x, h))

def Diverges (s : σ) : Prop := ∀ r, ¬ m.Finishes s r

def PartialCorrect (s : σ) (Q : Word → Heap → Prop) : Prop :=
  m.Safe s ∧ ∀ x h, m.Finishes s (.ok (x, h)) → Q x h

def TotalCorrect (s : σ) (Q : Word → Heap → Prop) : Prop :=
  m.PartialCorrect s Q ∧ m.Terminates s

theorem safe_iff_run (s : σ) : m.Safe s ↔ ∀ n f, m.run n s ≠ some (.error f) := by
  simp only [Safe, finishes_iff, not_exists]
  exact forall_comm

theorem diverges_iff (s : σ) : m.Diverges s ↔ ∀ n, m.run n s = none := by
  constructor
  · intro hd n
    cases e : m.run n s with
    | none => rfl
    | some r => exact (hd r (m.run_sound e)).elim
  · intro h r hr
    obtain ⟨n, hn⟩ := m.finishes_iff.mp hr
    simp [h] at hn

theorem terminates_safe {s : σ} (ht : m.Terminates s) : m.Safe s := by
  obtain ⟨_, _, h⟩ := ht
  intro f hf
  cases m.deterministic h hf

/-- An invariant can establish safety without a decreasing measure. -/
theorem safe_of_invariant (I : σ → Prop)
    (preserve : ∀ s, I s → match m.step s with
      | .next t => I t
      | .stop (.ok _) => True
      | .stop (.error _) => False)
    {s : σ} (init : I s) : m.Safe s := by
  rw [safe_iff_run]
  intro n f
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    have h := preserve s init
    rw [run]
    cases e : m.step s with
    | next t => rw [e] at h; exact ih h
    | stop r => rw [e] at h; cases r <;> simp_all

theorem Diverges.safe {m : Machine σ} {s : σ} (hd : m.Diverges s) : m.Safe s :=
  fun f => hd (.error f)

theorem Diverges.not_terminates {m : Machine σ} {s : σ} (hd : m.Diverges s) :
    ¬ m.Terminates s := by
  rintro ⟨x, h, ret⟩
  exact hd _ ret

/-- Feed each successful return into the next iteration, preserving faults.
This is a semantic driver, independent of the syntax of a particular loop. -/
def loop (restart : Word → Heap → σ) : Machine σ where
  step s := match m.step s with
    | .stop (.ok (x, h)) => .next (restart x h)
    | other => other

/-- The invariant only needs to hold at iteration boundaries. -/
theorem loop_diverges (restart : Word → Heap → σ) (I : σ → Prop)
    (body : ∀ s, I s → ∃ x h, m.Finishes s (.ok (x, h)) ∧ I (restart x h))
    {s : σ} (init : I s) : (m.loop restart).Diverges s := by
  rw [diverges_iff]
  obtain ⟨x, h, ret, inv⟩ := body s init
  clear init
  intro n
  induction n generalizing s x h with
  | zero => rfl
  | succ n ih =>
    rw [run]
    cases ret with
    | stop e =>
      obtain ⟨y, h', ret', inv'⟩ := body _ inv
      simp only [loop, e]
      exact ih y h' ret' inv'
    | next e rest =>
      simp only [loop, e]
      exact ih x h rest inv

/-- For a safe source, the target must be safe and agree on every return
(including the final heap) in both directions. This preserves divergence. -/
def Refines (s : σ) (source : Machine τ) (t : τ) : Prop :=
  source.Safe t → m.Safe s ∧ ∀ v, m.Finishes s (.ok v) ↔ source.Finishes t (.ok v)

theorem Refines.total {target : Machine σ} {source : Machine τ} {s : σ} {t : τ}
    (ref : target.Refines s source t) {Q} (h : source.TotalCorrect t Q) :
    target.TotalCorrect s Q := by
  obtain ⟨⟨hs, post⟩, x, heap, ret⟩ := h
  obtain ⟨safe, same⟩ := ref hs
  exact ⟨⟨safe, fun x h hx => post x h ((same _).mp hx)⟩, x, heap, (same _).mpr ret⟩

end Machine
end
end MetaCompilation.Runtime
