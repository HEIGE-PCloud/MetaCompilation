module
public import Sys.Storage
public import Sys.Syntax

/-! A word arena with stack allocation. Slot zero holds the next free
offset. The runtime handle is just a range. Tickets distinguish two
lifetimes that occupy exactly the same addresses. -/
open MetaCompilation.Runtime

namespace Sys.Arena
open Storage
@[expose] public section

structure Region where
  start : UInt32
  count : UInt32
  deriving Representation

def Region.limit (r : Region) := r.start.toNat + r.count.toNat

def Region.contains (r : Region) (i : Nat) := r.start.toNat ≤ i ∧ i < r.limit

structure Ticket where
  id : Nat
  region : Region

inductive Layout : List Ticket → UInt32 → Prop
  | empty : Layout [] 1
  | push {xs p n id} : Layout xs p → 0 < n.toNat →
      (p + n).toNat = p.toNat + n.toNat →
      (∀ t ∈ xs, t.id < id) → Layout (⟨id, ⟨p, n⟩⟩ :: xs) (p+n)

theorem Layout.positive (ok : Layout xs p) : 0 < p.toNat := by
  cases ok with
  | empty => decide
  | push _ pos eq _ => rw [eq]; omega

theorem Layout.bound (ok : Layout xs p) (mem : t ∈ xs) :
    0 < t.region.start.toNat ∧ t.region.limit ≤ p.toNat := by
  induction ok with
  | empty => contradiction
  | push prior _ eq _ ih =>
    rw [eq]
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨prior.positive, Nat.le_refl _⟩
    · exact ⟨(ih old).1, Nat.le_trans (ih old).2 (Nat.le_add_right _ _)⟩

theorem Layout.disjoint (ok : Layout xs p) :
    xs.Pairwise (fun newer older => older.region.limit ≤ newer.region.start.toNat ∧
      older.id < newer.id) := by
  induction ok with
  | empty => exact .nil
  | push prior _ _ age ih => exact .cons (fun t mem => ⟨(prior.bound mem).2, age t mem⟩) ih

theorem Layout.pop (ok : Layout (t :: xs) p) :
    Layout xs t.region.start ∧ t.region.start.toNat ≤ p.toNat ∧ ∀ old ∈ xs, old.id < t.id := by
  cases ok with
  | push prior _ eq older => exact ⟨prior, by rw [eq]; simp, older⟩

structure State where
  live : List Ticket
  next : Nat
  cursor : UInt32
  values : Nat → Option UInt32

def State.empty : State := ⟨[], 0, 1, fun _ => none⟩

def State.ticket (a : State) (n : UInt32) : Ticket := ⟨a.next, ⟨a.cursor, n⟩⟩

def State.push (a : State) (n : UInt32) : State :=
  ⟨a.ticket n :: a.live, a.next + 1, a.cursor + n,
    fun i => if i < a.cursor.toNat then a.values i else none⟩

def State.pop (a : State) (t : Ticket) : State :=
  { a with live := a.live.tail, cursor := t.region.start }

def State.write (a : State) (i : Nat) (x : UInt32) : State :=
  { a with values := fun j => if j = i then some x else a.values j }

def State.Expired (a : State) (t : Ticket) :=
  t.id < a.next ∧ ∀ u ∈ a.live, u.id ≠ t.id

variable {a : State} {t : Ticket}

theorem State.Expired.stale (old : a.Expired t) : t ∉ a.live :=
  fun mem => old.2 t mem rfl

theorem State.Expired.push (old : a.Expired t) (n : UInt32) : (a.push n).Expired t := by
  refine ⟨Nat.lt_succ_of_lt old.1, ?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | mem
  · exact Nat.ne_of_gt old.1
  exact old.2 u mem

theorem State.Expired.pop (old : a.Expired t) (u : Ticket) : (a.pop u).Expired t :=
  ⟨old.1, fun v mem => old.2 v (List.mem_of_mem_tail mem)⟩

theorem State.Expired.write (old : a.Expired t) (i : Nat) (x : UInt32) :
    (a.write i x).Expired t := old

theorem State.uninitialized (a : State) (n : UInt32) (inNew : (a.ticket n).region.contains i) :
    (a.push n).values i = none := ite_eq_right (Nat.not_lt.mpr inNew.1)

structure Models (s : Slice) (h : Heap) (own : Bool) (a : State) : Prop where
  layout : Layout a.live a.cursor
  age : ∀ t ∈ a.live, t.id < a.next
  fits : a.cursor.toNat ≤ s.size.toNat
  data : ∃ f, Raw s h own f ∧ f 0 = some a.cursor.toBitVec ∧
    ∀ i, 0 < i → i < a.cursor.toNat → ∀ x, a.values i = some x → f i = some x.toBitVec

theorem Models.expire {a : State} (ok : Models s h own a) (head : a.live = t :: rest) :
    (a.pop t).Expired t := by
  have layout := ok.layout
  rw [head] at layout
  refine ⟨ok.age _ (by rw [head]; simp), ?_⟩
  intro u mem
  simp only [State.pop, head, List.tail_cons] at mem
  exact Nat.ne_of_lt (layout.pop.2.2 u mem)

theorem Models.access {a : State} (ok : Models s h own a) (mem : t ∈ a.live)
    (i : UInt32) (bound : i.toNat < t.region.count.toNat) :
    (t.region.start + i).toNat = t.region.start.toNat + i.toNat ∧
      0 < (t.region.start + i).toNat ∧ (t.region.start + i).toNat < a.cursor.toNat := by
  obtain ⟨start, limit⟩ := ok.layout.bound mem
  unfold Region.limit at limit
  have := a.cursor.toNat_lt
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

end
end Sys.Arena
