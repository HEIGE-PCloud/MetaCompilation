module
public import Sys.Separation
public import Sys.Vector

/-! Allocation ownership is a separate resource from access to the words.
It can stay with the owner while a word range is on loan. Releasing a
buffer requires collecting all its words and the deallocation right. -/
open MetaCompilation.Runtime

namespace Sys.Sep
@[expose] public section

structure Resource where
  words : Assertion
  tokens : Slice → Prop

namespace Resource

def Holds (a : Resource) (h : Heap) : Prop :=
  a.words.holds h ∧ ∀ s, a.tokens s →
    ∃ b, h[s.base.id]?.join = some b ∧ b.size = s.size ∧ b.owned = true

def Compatible (a b : Resource) : Prop :=
  a.words.perm.Compatible b.words.perm ∧
  ∀ s, a.tokens s → ∀ t, b.tokens t → s.base ≠ t.base

def sep (a b : Resource) : Resource where
  words := (a.words.sep b.words).sep (.pure
    (∀ s, a.tokens s → ∀ t, b.tokens t → s.base ≠ t.base))
  tokens s := a.tokens s ∨ b.tokens s

def borrow (words : Assertion) : Resource := ⟨words, fun _ => False⟩
def token (s : Slice) : Resource := ⟨.pure True, (· = s)⟩

def range (s : Slice) (l : Location) := l.base = s.base ∧ l.index < s.size.toNat

def region (s : Slice) : Assertion where
  perm := .exclusive (range s)
  holds h := ∀ l, range s l → (observe h l).isSome
  live ok := ok
  stable ok same l read := by rw [← same l read]; exact ok l read

def whole (s : Slice) := (token s).sep (borrow (region s))

variable {a b f : Resource} {s : Slice} {h h' : Heap}

theorem sep_iff : (a.sep b).Holds h ↔ a.Compatible b ∧ a.Holds h ∧ b.Holds h := by
  have emp : (a.words.sep b.words).perm.Compatible (.empty) := by
    simp [Permission.Compatible, Permission.empty, Permission.shared]
  simp only [Holds, sep, Assertion.sep, Assertion.pure, Compatible] at *
  grind

theorem token_unique (s t : Slice) (same : s.base = t.base) :
    ¬ (token s).Compatible (token t) := fun both => both.2 s rfl t rfl same

theorem token_lend (s : Slice) (w : Assertion) : (token s).Compatible (borrow w) := by
  simp [Compatible, token, borrow, Assertion.pure, Permission.empty,
    Permission.shared, Permission.Compatible]

theorem whole_iff : (whole s).Holds h ↔ (token s).Holds h := by
  rw [whole, sep_iff]
  refine ⟨fun ok => ok.2.1, fun ok => ⟨token_lend .., ok, ?_, fun _ e => False.elim e⟩⟩
  obtain ⟨b, found, size, _⟩ := ok.2 s rfl
  rintro l ⟨base, bound⟩
  simp [observe, base, found, size, bound]

theorem compatible_whole : (whole s).Compatible f ↔
    (∀ l, f.words.perm.read l → ¬ range s l) ∧
    (∀ t, f.tokens t → s.base ≠ t.base) := by
  simp only [whole, sep, token, borrow, Compatible, Assertion.sep, Assertion.pure,
    Permission.join, Permission.empty, Permission.shared, Permission.Compatible,
    region, Permission.exclusive]
  have := f.words.perm.readable
  grind

private theorem read_live (ok : f.Holds h) (read : f.words.perm.read l) :
    ∃ b, h[l.base.id]?.join = some b ∧ l.index < b.size.toNat := by
  have live := f.words.live ok.1 l read
  cases e : h[l.base.id]?.join with
  | none => simp [observe, e] at live
  | some b =>
    refine ⟨b, rfl, ?_⟩
    simp [observe, e] at live
    exact live

theorem fresh_compatible (ok : f.Holds h) (fresh : h.size ≤ s.base.id) :
    (whole s).Compatible f := by
  rw [compatible_whole]
  constructor
  · rintro l read ⟨base, _⟩
    obtain ⟨b, found, _⟩ := read_live ok read
    simp [base, Array.getElem?_eq_none fresh] at found
  · intro t tok eq
    obtain ⟨b, found, _⟩ := ok.2 t tok
    simp [← eq, Array.getElem?_eq_none fresh] at found

/-- Preservation of arbitrary framed word assertions and other allocation
tokens, even if the old or the framed allocations have capacity zero. -/
theorem keep (ok : ((whole s).sep f).Holds h)
    (same : ∀ j, j < h.size → s.base.id ≠ j → h'[j]? = h[j]?) : f.Holds h' := by
  obtain ⟨apart, owned, frame⟩ := sep_iff.mp ok
  obtain ⟨words, tokens⟩ := compatible_whole.mp apart
  obtain ⟨buf, header, len, _⟩ := (whole_iff.mp owned).2 s rfl
  have stable {b₀ : Buffer} (r : Ref) (ne : s.base ≠ r) (live : h[r.id]?.join = some b₀) :
      h'[r.id]?.join = some b₀ := by
    have bound : r.id < h.size := by
      apply Nat.lt_of_not_ge
      intro bad
      simp [Array.getElem?_eq_none bad] at live
    rw [same r.id bound (fun eq => ne (congrArg Ref.mk eq)), live]
  constructor
  · apply f.words.stable frame.1
    intro l read
    obtain ⟨b, found, bound⟩ := read_live frame read
    have ne : s.base ≠ l.base := by
      intro eq
      rw [← eq, header] at found
      cases found
      exact words l read ⟨eq.symm, len ▸ bound⟩
    simp [observe, stable l.base ne found, found]
  · intro t tok
    obtain ⟨b, found, header⟩ := frame.2 t tok
    exact ⟨_, stable t.base (tokens t tok) found, header⟩

theorem release_rule (ok : ((whole s).sep f).Holds h) (p : Policy) (hist : History) :
    s.release.Triple p h hist fun _ after events =>
      after[s.base.id]? = some none ∧ f.Holds after ∧ events = hist := by
  obtain ⟨buf, header, len, owned⟩ := (whole_iff.mp (sep_iff.mp ok).2.1).2 s rfl
  have live : s.base.id < h.size := by
    apply Nat.lt_of_not_ge
    intro bad
    simp [Array.getElem?_eq_none bad] at header
  have step : Heap.dealloc s.size s.base h = .ok ((), Vec.dropBuffer s h) := by
    simp [Heap.dealloc, Heap.lookup, header, len, owned, Bind.bind, Except.bind, Vec.dropBuffer]
  exact triple_atomic step ⟨by simp [Vec.dropBuffer, live],
    keep ok (fun _ _ ne => Array.getElem?_setIfInBounds_ne ne), rfl⟩

theorem vector (own : Vec.Owns s h xs) : (whole s).Holds h := by
  apply whole_iff.mpr
  refine ⟨trivial, ?_⟩
  rintro _ rfl
  exact ⟨Vec.buffer _ xs, by rw [own.2]; rfl, rfl, rfl⟩

theorem transfer (ok : ((whole s).sep f).Holds h)
    (own : Vec.Owns dst h' xs) (change : Vec.Change s h hist dst h' events) :
    ((whole dst).sep f).Holds h' := by
  apply sep_iff.mpr
  rcases change with ⟨rfl, _, _, same⟩ | ⟨moved, _⟩
  · exact ⟨(sep_iff.mp ok).1, vector own, keep ok (fun j _ => same j)⟩
  · exact ⟨fresh_compatible (sep_iff.mp ok).2.2 (Nat.le_of_eq moved.freshId.symm), vector own, keep ok moved.frame⟩

theorem push_rule (xs : List UInt32) (t : IndexWidth) (ρ : Env [.slice, .u32, .u32])
    (pre : (Vec.pushSpec xs t).pre ρ h hist) (ok : ((whole (ρ .here)).sep f).Holds h) :
    (Vec.push.denote ρ).Triple (allocator t) h hist fun dst after events =>
      (Vec.pushSpec xs t).post ρ h hist dst after events ∧ ((whole dst).sep f).Holds after := by
  apply (Vec.pushSpec xs t).use pre
  exact fun _ _ _ post => ⟨post, transfer ok post.1 post.2⟩

end Resource
end
end Sys.Sep
