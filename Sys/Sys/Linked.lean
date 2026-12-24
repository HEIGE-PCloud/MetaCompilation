module
public import Sys.PointsTo

/-! Arena-relative singly linked nodes. Word zero is the root link.
Each odd offset points at the payload, followed by the next link.
The zero link terminates traversal. Nodes may appear in any order. -/
open MetaCompilation.Runtime

namespace Sys.Linked
open Sys.Sep
@[expose] public section

structure Node where
  addr : UInt32
  value : UInt32
  deriving DecidableEq, Repr

def head : List Node → UInt32
  | [] => 0
  | x :: _ => x.addr

def Valid (s : Slice) (p : UInt32) := p.toNat % 2 = 1 ∧ p.toNat + 1 < s.size.toNat

theorem Valid.next (ok : Valid s p) : (p + 1).toNat = p.toNat + 1 := by
  have := ok.2
  rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by rfl, Nat.mod_eq_of_lt (by have := s.size.toNat_lt; omega)]

theorem Valid.nonzero (ok : Valid s p) : p ≠ 0 := by
  intro eq
  rw [eq] at ok
  exact absurd ok.1 (by decide)

def atWord (s : Slice) (p x : UInt32) :=
  point .exclusive s p true (some x.toBitVec)

def node (s : Slice) (x : Node) (next : UInt32) : Assertion :=
  ((atWord s x.addr x.value).sep (atWord s (x.addr + 1) next)).sep (.pure (Valid s x.addr))

def chain (s : Slice) : List Node → Assertion
  | [] => .pure True
  | x :: xs => (node s x (head xs)).sep (chain s xs)

variable {s : Slice} {h h' : Heap} {x : Node} {xs : List Node} {l : Location} {p : UInt32}

theorem node_read :
    (node s x p).perm.read l ↔ l = ⟨s.base, x.addr.toNat⟩ ∨ l = ⟨s.base, (x.addr + 1).toNat⟩ := by
  simp [node, atWord, point, Assertion.slots, Assertion.sep, Assertion.pure, Permission.join,
    Permission.empty, Permission.shared, Access.permission, Permission.exclusive]

theorem node_write :
    (node s x p).perm.write l ↔ (node s x p).perm.read l := by
  simp [node, atWord, point, Assertion.slots, Assertion.sep, Assertion.pure, Permission.join,
    Permission.empty, Permission.shared, Access.permission, Permission.exclusive]

theorem node_iff : (node s x p).holds h ↔ Valid s x.addr ∧
    (atWord s x.addr x.value).holds h ∧ (atWord s (x.addr + 1) p).holds h := by
  refine ⟨fun ok => ⟨ok.2.2, ok.2.1.2⟩, ?_⟩
  rintro ⟨valid, data, next⟩
  refine ⟨?_, ⟨?_, data, next⟩, valid⟩
  · simp [Assertion.pure, Permission.Compatible, Permission.empty, Permission.shared]
  · apply (Permission.exclusive_iff _ _).mpr
    rintro _ rfl eq
    have same : x.addr.toNat = (x.addr + 1).toNat := congrArg Location.index eq
    rw [valid.next] at same
    omega

theorem chain_read : (chain s xs).perm.read l ↔
    ∃ x ∈ xs, l = ⟨s.base, x.addr.toNat⟩ ∨ l = ⟨s.base, (x.addr + 1).toNat⟩ := by
  induction xs with
  | nil => simp [chain, Assertion.pure, Permission.empty, Permission.shared]
  | cons x xs ih =>
    simp only [chain, Assertion.sep, Permission.join, node_read, ih, List.mem_cons]
    grind

theorem chain_valid (ok : (chain s xs).holds h) (mem : x ∈ xs) : Valid s x.addr := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact (node_iff.mp ok.2.1).1
    · exact ih ok.2.2 rest

/-- Separation rules out a second occurrence of any link, including
cycles whose data happen to agree. -/
theorem acyclic (ok : (chain s xs).holds h) : (xs.map Node.addr).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons y ys ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih ok.2.2⟩
    intro dup
    obtain ⟨z, mem, eq⟩ := List.mem_map.mp dup
    exact ok.1.1 _ (node_write.mpr (node_read.mpr (.inl rfl)))
      (chain_read.mpr ⟨z, mem, .inl (by rw [eq])⟩)

theorem chain_pos (ok : (chain s xs).holds h) (read : (chain s xs).perm.read l) :
    0 < l.index := by
  obtain ⟨y, mem, eq⟩ := chain_read.mp read
  have valid := chain_valid ok mem
  have := valid.1
  rcases eq with rfl | rfl
  · change 0 < y.addr.toNat; omega
  · change 0 < (y.addr + 1).toNat; rw [valid.next]; omega

theorem chain_tail (ok : (chain s xs).holds h) (i : Nat) :
    (chain s (xs.drop i)).holds h := by
  induction i generalizing xs with
  | zero => simpa
  | succ i ih =>
    cases xs with
    | nil => trivial
    | cons y ys => exact ih ok.2.2

/-- A frame for writes within an existing arena. Ownership and liveness
of the arena itself follow separately from the root assertion. -/
structure Frame (s : Slice) (before after : Heap) : Prop where
  size : after.size = before.size
  other : ∀ j, s.base.id ≠ j → after[j]? = before[j]?

theorem Frame.refl (s : Slice) (h : Heap) : Frame s h h := ⟨rfl, fun _ _ => rfl⟩

theorem Frame.trans (a : Frame s h h') (b : Frame s h' h'') : Frame s h h'' :=
  ⟨b.size.trans a.size, fun _ ne => (b.other _ ne).trans (a.other _ ne)⟩

def Live (s : Slice) (h : Heap) :=
  ∃ b, h[s.base.id]?.join = some b ∧ b.size = s.size ∧ b.owned = true

theorem live (ok : (atWord s i p).holds h) : Live s h := by
  obtain ⟨b, found, size, owned, _⟩ := point_live ok
  exact ⟨b, found, size, owned⟩

structure Write (s : Slice) (i : UInt32) (before after : Heap) : Prop extends Frame s before after where
  keeps : Preserves (.exclusive (· = ⟨s.base, i.toNat⟩)) before after

theorem put (ok : Live s h) (i x : UInt32) (bound : i.toNat < s.size.toNat) :
    ∃ after, s.store i x h = .ok ((), after) ∧ (atWord s i x).holds after ∧ Write s i h after := by
  obtain ⟨b, found, size, owned⟩ := ok
  have slot : (point .exclusive s i true (b.cell i.toNat)).holds h := by
    rw [point_iff]
    simp [Sys.Sep.observe, found, size, bound, owned]
  obtain ⟨after, step, new⟩ := store_point slot x
  refine ⟨after, step, new, ⟨?_, store_preserves step⟩⟩
  simp [Slice.store, Heap.store, Heap.lookup, found, size, Slice.index_exact,
    bound, Bind.bind, Except.bind] at step
  subst after
  exact ⟨Array.size_setIfInBounds, fun _ ne => Array.getElem?_setIfInBounds_ne ne⟩

theorem Write.inside {perm : Permission} (step : Write s i h h') (member : perm.write ⟨s.base, i.toNat⟩) :
    Preserves perm h h' := by
  intro l off
  exact step.keeps l (fun eq => off (eq.symm ▸ member))

theorem Write.keepsWord (step : Write s i h h') (ok : (atWord s j x₀).holds h)
    (different : i.toNat ≠ j.toNat) : (atWord s j x₀).holds h' := by
  rw [atWord, point_iff] at *
  rw [← step.keeps _ (fun e => different (congrArg Location.index e.symm)) (by rw [ok]; rfl), ok]

theorem Write.keepsChain (step : Write s i h h') (ok : (chain s xs).holds h)
    (off : ¬ (chain s xs).perm.read ⟨s.base, i.toNat⟩) : (chain s xs).holds h' :=
  (chain s xs).stable ok fun l read =>
    step.keeps l (fun eq => off (eq ▸ read)) ((chain s xs).live ok l read)

theorem Write.root (step : Write s 0 h h') (ok : (chain s xs).holds h) :
    (chain s xs).holds h' :=
  step.keepsChain ok (fun read => Nat.lt_irrefl 0 (chain_pos ok read))

theorem putRoot (ok : (atWord s 0 p).holds h) (v : UInt32) :
    ∃ after, s.store 0 v h = .ok ((), after) ∧ (atWord s 0 v).holds after ∧ Write s 0 h after :=
  put (live ok) _ _ (point_live ok).choose_spec.2.2.2.1


theorem node_compatible {a : Assertion} :
    (node s x p).perm.Compatible a.perm ↔
      ¬ a.perm.read ⟨s.base, x.addr.toNat⟩ ∧ ¬ a.perm.read ⟨s.base, (x.addr+1).toNat⟩ := by
  constructor
  · intro ok
    exact ⟨ok.1 _ (node_write.mpr (node_read.mpr (.inl rfl))),
      ok.1 _ (node_write.mpr (node_read.mpr (.inr rfl)))⟩
  · intro clear
    have apart : ∀ l, (node s x p).perm.read l → ¬ a.perm.read l := by
      intro l read
      rcases node_read.mp read with rfl | rfl
      · exact clear.1
      · exact clear.2
    exact ⟨fun l w => apart l (node_write.mp w), fun l w r => apart l r (a.perm.readable l w)⟩

/-- Move the first node of the remaining chain to the front of the
reversed prefix. Only its link and the root slot change. -/
theorem flip {ys : List Node} (root : (atWord s 0 x.addr).holds h)
    (both : ((chain s (x :: xs)).sep (chain s ys)).holds h) :
    ∃ mid after,
      s.store (x.addr + 1) (head ys) h = .ok ((), mid) ∧
      s.store 0 (head xs) mid = .ok ((), after) ∧
      (atWord s 0 (head xs)).holds after ∧
      ((chain s xs).sep (chain s (x :: ys))).holds after ∧
      Write s (x.addr + 1) h mid ∧ Write s 0 mid after := by
  obtain ⟨apart, ⟨disjoint, owned, rest⟩, prev⟩ := both
  obtain ⟨valid, value, _⟩ := node_iff.mp owned
  obtain ⟨left, right⟩ := Permission.join_compatible.mp apart
  obtain ⟨mid, link, updated, changed⟩ := put (live root) (x.addr + 1) (head ys)
    (by rw [valid.next]; exact valid.2)
  have cursor := changed.keepsWord root (by rw [valid.next]; exact Nat.succ_ne_zero _)
  have now := node_iff.mpr ⟨valid, changed.keepsWord value
    (by rw [valid.next]; omega), updated⟩
  have oldTail := changed.keepsChain rest (node_compatible.mp disjoint).2
  have oldPrev := changed.keepsChain prev (node_compatible.mp left).2
  obtain ⟨after, write, start, done⟩ := putRoot cursor (head xs)
  have a : (node s x (head ys)).perm.Compatible (chain s xs).perm :=
    node_compatible.mpr (node_compatible.mp disjoint)
  have b : (node s x (head ys)).perm.Compatible (chain s ys).perm :=
    node_compatible.mpr (node_compatible.mp left)
  have pushed : (chain s (x :: ys)).holds mid := ⟨b, now, oldPrev⟩
  exact ⟨mid, after, link, write, start,
    ⟨Permission.compatible_join.mpr ⟨a.symm, right⟩, done.root oldTail, done.root pushed⟩,
    changed, done⟩


theorem word_unique (a : (atWord s i p).holds h) (b : (atWord s i q).holds h) : p = q :=
  UInt32.toBitVec_inj.mp (congrArg Prod.fst (Except.ok.inj ((load_point a).symm.trans (load_point b))))

/-- A root determines both the addresses and the payloads, even when the
two candidate shapes were given with different lengths. -/
theorem chain_unique (a : (chain s xs).holds h) (b : (chain s ys).holds h)
    (start : head xs = head ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact absurd start.symm (node_iff.mp b.2.1).1.nonzero
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd start (node_iff.mp a.2.1).1.nonzero
    | cons y ys =>
      obtain ⟨_, data, next⟩ := node_iff.mp a.2.1
      obtain ⟨_, data', next'⟩ := node_iff.mp b.2.1
      change x.addr = y.addr at start
      rw [start] at data next
      have same : x = y := by
        have := word_unique data data'
        cases x; cases y; congr
      rw [same, ih a.2.2 b.2.2 (word_unique next next')]


end
end Sys.Linked
