module
public import Sys.Safety
public import Sys.Slice

/-! Word-granular separation logic for sequential Sys computations.
Read permission is duplicable. Write permission excludes every other
reader or writer. The heap remains the interpreter's concrete heap. -/
open MetaCompilation.Runtime

namespace Sys.Sep
@[expose] public section

structure Location where
  base : Ref
  index : Nat
  deriving DecidableEq

/-- Include liveness, capacity, allocation ownership and initialization in
the observation. A retired slot is different from a live unwritten word. -/
structure Slot where
  size : UInt32
  owned : Bool
  value : Option Word

def observe (h : Heap) (l : Location) : Option Slot := do
  let b ← h[l.base.id]?.join
  if l.index < b.size.toNat then some ⟨b.size, b.owned, b.cell l.index⟩ else none

structure Permission where
  read : Location → Prop
  write : Location → Prop
  readable : ∀ l, write l → read l

namespace Permission

def shared (r : Location → Prop) : Permission := ⟨r, fun _ => False, by simp⟩
def exclusive (r : Location → Prop) : Permission := ⟨r, r, fun _ => id⟩
def empty := shared fun _ => False

def join (a b : Permission) : Permission where
  read l := a.read l ∨ b.read l
  write l := a.write l ∨ b.write l
  readable l := Or.imp (a.readable l) (b.readable l)

def Compatible (a b : Permission) : Prop :=
  (∀ l, a.write l → ¬ b.read l) ∧ (∀ l, b.write l → ¬ a.read l)

variable {a b c : Permission}

theorem Compatible.symm (ok : a.Compatible b) : b.Compatible a := ⟨ok.2, ok.1⟩

theorem shared_compatible (r s) : (shared r).Compatible (shared s) := by
  simp [shared, Compatible]

theorem exclusive_iff (r s) :
    (exclusive r).Compatible (exclusive s) ↔ ∀ l, r l → ¬ s l :=
  ⟨fun h => h.1, fun h => ⟨h, fun l hs hr => h l hr hs⟩⟩

theorem compatible_join : a.Compatible (join b c) ↔ a.Compatible b ∧ a.Compatible c := by
  constructor
  · intro h
    exact ⟨⟨fun l w r => h.1 l w (.inl r), fun l w => h.2 l (.inl w)⟩,
      ⟨fun l w r => h.1 l w (.inr r), fun l w => h.2 l (.inr w)⟩⟩
  · rintro ⟨hb, hc⟩
    exact ⟨fun l w r => r.elim (hb.1 l w) (hc.1 l w),
      fun l w => w.elim (hb.2 l) (hc.2 l)⟩

theorem join_compatible : (join a b).Compatible c ↔ a.Compatible c ∧ b.Compatible c :=
  ⟨fun h => (compatible_join.mp h.symm).imp Compatible.symm Compatible.symm,
    fun h => (compatible_join.mpr (h.imp Compatible.symm Compatible.symm)).symm⟩

@[ext] theorem ext {a b : Permission} (r : ∀ l, a.read l ↔ b.read l)
    (w : ∀ l, a.write l ↔ b.write l) : a = b := by
  cases a; cases b
  congr
  · exact funext fun l => propext (r l)
  · exact funext fun l => propext (w l)

theorem join_comm (a b : Permission) : a.join b = b.join a := by
  ext <;> exact or_comm

theorem join_assoc (a b c : Permission) : (a.join b).join c = a.join (b.join c) := by
  ext <;> exact or_assoc

theorem join_empty (a : Permission) : a.join empty = a := by
  ext <;> simp [join, empty, shared]

end Permission

/-- Assertions depend only on the live words they claim. -/
structure Assertion where
  perm : Permission
  holds : Heap → Prop
  live : ∀ {h}, holds h → ∀ l, perm.read l → (observe h l).isSome
  stable : ∀ {h h'}, holds h → (∀ l, perm.read l → observe h l = observe h' l) → holds h'

namespace Assertion

def pure (P : Prop) : Assertion where
  perm := .empty
  holds _ := P
  live _ _ r := False.elim r
  stable h _ := h

def sep (a b : Assertion) : Assertion where
  perm := a.perm.join b.perm
  holds h := a.perm.Compatible b.perm ∧ a.holds h ∧ b.holds h
  live ok l r := r.elim (a.live ok.2.1 l) (b.live ok.2.2 l)
  stable ok same := ⟨ok.1, a.stable ok.2.1 (fun l r => same l (.inl r)),
    b.stable ok.2.2 (fun l r => same l (.inr r))⟩

@[ext] theorem ext {a b : Assertion} (p : a.perm = b.perm)
    (ok : ∀ h, a.holds h ↔ b.holds h) : a = b := by
  cases a; cases b
  congr
  exact funext fun h => propext (ok h)

theorem sep_comm (a b : Assertion) : a.sep b = b.sep a := by
  apply ext (Permission.join_comm ..)
  intro h
  exact ⟨fun ok => ⟨ok.1.symm, ok.2.2, ok.2.1⟩, fun ok => ⟨ok.1.symm, ok.2.2, ok.2.1⟩⟩

theorem sep_assoc (a b c : Assertion) : (a.sep b).sep c = a.sep (b.sep c) := by
  apply ext (Permission.join_assoc ..)
  intro h
  simp only [sep, Permission.compatible_join, Permission.join_compatible]
  grind

theorem sep_emp (a : Assertion) : a.sep (pure True) = a := by
  apply ext (Permission.join_empty _)
  simp [sep, pure, Permission.Compatible, Permission.empty, Permission.shared]

/-- Logical contents of a collection of words. The same definition works
for noncontiguous views and words in different allocations. -/
def slots (p : Permission) (expected : Location → Slot) : Assertion where
  perm := p
  holds h := ∀ l, p.read l → observe h l = some (expected l)
  live ok l r := by rw [ok l r]; rfl
  stable ok same l r := (same l r).symm.trans (ok l r)

theorem split (p q : Permission) (disjoint : p.Compatible q) (values : Location → Slot) :
    slots (p.join q) values = (slots p values).sep (slots q values) := by
  refine ext rfl ?_
  intro h
  exact ⟨fun ok => ⟨disjoint, fun l r => ok l (.inl r), fun l r => ok l (.inr r)⟩,
    fun ok l r => r.elim (ok.2.1 l) (ok.2.2 l)⟩

theorem duplicate (r : Location → Prop) (values : Location → Slot) :
    let a := slots (.shared r) values
    a = a.sep a := by
  have eq : (Permission.shared r).join (.shared r) = .shared r := by
    ext <;> simp [Permission.join]
  exact (congrArg (fun p => slots p values) eq).symm.trans
    (split _ _ (Permission.shared_compatible r r) _)

end Assertion

/-- Existing live words outside the write set are preserved. Fresh
allocations need no advance permission from the caller. -/
def Preserves (p : Permission) (h h' : Heap) : Prop :=
  ∀ l, ¬ p.write l → (observe h l).isSome → observe h l = observe h' l

theorem Preserves.refl (p : Permission) (h : Heap) : Preserves p h h := fun _ _ _ => rfl

theorem Preserves.trans (first : Preserves p h h') (second : Preserves p h' h'') :
    Preserves p h h'' := by
  intro l off live
  have eq := first l off live
  exact eq.trans (second l off (eq ▸ live))

theorem Preserves.frame (writes : Preserves p h h') (frame : Assertion)
    (sep : p.Compatible frame.perm) (ok : frame.holds h) : frame.holds h' :=
  frame.stable ok fun l read => writes l (fun w => sep.1 l w read) (frame.live ok l read)

/-- A verified computation has a postcondition and a bound on changes to
the old heap. This form supports framing even for a history-dependent policy. -/
def Rule (x : Sys α) (p : Policy) (P : Assertion)
    (Q : α → History → Assertion) (hist : History) : Prop :=
  ∀ h, P.holds h → x.Triple p h hist fun a h' events =>
    (Q a events).holds h' ∧ Preserves P.perm h h'

theorem Rule.frame {x : Sys α} {Q : α → History → Assertion} (rule : Rule x p P Q hist)
    (F : Assertion) (compatible : ∀ a events, (Q a events).perm.Compatible F.perm) :
    Rule x p (P.sep F) (fun a events => (Q a events).sep F) hist := by
  rintro h ⟨sep, hp, hf⟩
  apply (rule h hp).mono
  rintro a h' events ⟨post, changed⟩
  exact ⟨⟨compatible a events, post, changed.frame F sep hf⟩,
    fun l off => changed l fun w => off (.inl w)⟩

end
end Sys.Sep
