module
public import Sys.HashBucket

open MetaCompilation.Runtime

namespace Sys.Hash
open Sys.Storage
@[expose] public section

structure Table where
  storage : Slice
  count : UInt32
  deriving Representation

abbrev Handle := Value (reprTy Table)

structure Ready (s : Slice) (n : UInt32) : Prop where
  positive : 0 < n.toNat
  space : 5 * n.toNat ≤ s.size.toNat

def Located (n : UInt32) (i : Nat) (b : Bucket) :=
  ∀ k, b.lookup k ≠ none → index n k = i

structure Rep (t : Handle) (h : Heap) (own : Bool) (rows : Rows) : Prop where
  ready : Ready t.1 t.2
  good : ∀ i, i < t.2.toNat → (rows i).Good
  located : ∀ i, i < t.2.toNat → Located t.2 i (rows i)
  data : Images t.1 h own t.2.toNat rows

theorem Ready.bound {n : UInt32} (ok : Ready s n) (key : UInt32) :
    index n key < n.toNat := Nat.mod_lt _ ok.positive

theorem Ready.base {n : UInt32} (ok : Ready s n) (i : UInt32)
    (lt : i.toNat < n.toNat) : (5 * i).toNat = 5 * i.toNat := by
  have := ok.space
  have := s.size.toNat_lt
  rw [UInt32.toNat_mul, show (5 : UInt32).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega)]

def locate := sys% (n : UInt32, key : UInt32) do
  let x := key * 2654435761
  let q ← checkedDiv x n
  return 5 * (x - q * n)

def loadRow := sys% (t : Table, key : UInt32) do
  let s := field Table.storage t
  let n := field Table.count t
  let pos ← call locate n key
  let image ← call read s pos
  let row ← call unpack image
  return (pos, row)

def saveRow := sys% (t : Table, pos : UInt32, row : Bucket) do
  let s := field Table.storage t
  let image ← call pack row
  call write s pos image

def initTable := sys% (s : Slice, n : UInt32) do
  let zero := make Image.mk 0 0 0 0 0
  fold n () fun i unused => do
    let pos := 5 * i
    call write s pos zero
  return make Table.mk s n

def locateSpec (p : Policy) : Contract locate p where
  pre := fun ρ _ _ => ∃ s, Ready s (ρ .here)
  post := fun ρ h hist x h' events =>
    h' = h ∧ events = hist ∧ x.toNat = 5 * index (ρ .here) (ρ (.there .here))
  correct := by
    rintro ρ h hist ⟨s, ready⟩
    unfold locate
    apply Program.wp_sound
    simp only [Program.wp, Env.push, Expr.eval]
    have nz : ρ .here ≠ 0 := fun eq =>
      Nat.ne_of_gt ready.positive (congrArg UInt32.toNat eq)
    refine ⟨nz, trivial, trivial, ?_⟩
    let n := ρ .here
    let x := mix (ρ (.there .here))
    have inside : (x - x / n * n).toNat < n.toNat := by
      rw [mod_exact]
      exact ready.bound _
    exact (ready.base _ inside).trans (congrArg (5 * ·) (mod_exact x n))

def loadSpec (rows : Rows) (own : Bool) (p : Policy) : Contract loadRow p where
  pre := fun ρ h _ => Rep (ρ .here) h own rows
  post := fun ρ h hist pair h' events =>
    let i := index (ρ .here).2 (ρ (.there .here))
    h' = h ∧ events = hist ∧ pair.1.toNat = 5*i ∧ pair.2 = Representation.pack (rows i)
  correct := by
    intro ρ h hist rep
    unfold loadRow Table.storage.sysField Table.count.sysField
    sys_wp
    let n : UInt32 := (ρ .here).2
    let key := ρ (.there .here)
    let i := index n key
    have inside : i < n.toNat := rep.ready.bound key
    apply (locateSpec p).use
    · exact ⟨_, rep.ready⟩
    rintro pos _ _ ⟨rfl, rfl, off⟩
    have space : 5*i + 5 ≤ (ρ .here).1.size.toNat := by
      have cap : 5*n.toNat ≤ (ρ .here).1.size.toNat := rep.ready.space
      omega
    apply (readSpec (rows i).image p).use
    · obtain ⟨f, raw, atRow⟩ := rep.data
      exact ⟨f, own, 5*i, raw, atRow i inside, off, space⟩
    rintro image _ _ ⟨rfl, rfl, rfl⟩
    apply (unpackSpec (rows i) p).use
    · rfl
    rintro b _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, off, rfl⟩

def saveSpec (rows : Rows) (own : Bool) (i : Nat) (b : Bucket) (p : Policy) :
    Contract saveRow p where
  pre := fun ρ h _ => Rep (ρ .here) h own rows ∧ i < (ρ .here).2.toNat ∧
    (ρ (.there .here)).toNat = 5*i ∧ ρ (.there (.there .here)) = Representation.pack b ∧
    b.Good ∧ Located (ρ .here).2 i b
  post := fun ρ h hist _ h' events =>
    Rep (ρ .here) h' own (set rows i b) ∧ Storage.Frame (ρ .here).1 h h' ∧ events = hist
  correct := by
    rintro ρ h hist ⟨rep, lt, off, row, good, located⟩
    unfold saveRow Table.storage.sysField
    sys_wp
    apply (packSpec b p).use
    · exact row
    rintro image _ _ ⟨rfl, rfl, rfl⟩
    obtain ⟨f, raw, atRow⟩ := rep.data
    apply (writeSpec f own (5*i) b.image p).use
    · have cap := rep.ready.space
      have space : 5*i + 5 ≤ (ρ .here).1.size.toNat := by omega
      exact ⟨raw, off, space, rfl⟩
    rintro _ after events ⟨stored, frame, rfl⟩
    refine ⟨⟨rep.ready, ?_, ?_, _, stored, ?_⟩, frame, rfl⟩
    · intro j hj
      unfold set
      split
      · exact good
      · exact rep.good _ hj
    · intro j hj
      unfold set
      split
      · subst j; exact located
      · exact rep.located _ hj
    · intro j hj
      unfold set
      split
      · subst j; exact replace_at
      · exact (atRow _ hj).other (by assumption)

def emptyRows : Rows := fun _ => .empty

def initSpec (own : Bool) (p : Policy) : Contract initTable p where
  pre := fun ρ h _ => Ready (ρ .here) (ρ (.there .here)) ∧ ∃ f, Raw (ρ .here) h own f
  post := fun ρ h hist table after events =>
    table = (ρ .here, ρ (.there .here)) ∧ Rep table after own emptyRows ∧
      Storage.Frame (ρ .here) h after ∧ events = hist
  correct := by
    rintro ρ h hist ⟨ok, f, raw⟩
    unfold initTable Table.mk.sysBuild Image.mk.sysBuild
    sys_wp
    sys_loop (fun i _ heap events =>
      Images (ρ .here) heap own i emptyRows ∧ Storage.Frame (ρ .here) h heap ∧ events = hist)
    · exact ⟨⟨f, raw, by simp⟩, Storage.Frame.refl _ _, rfl⟩
    · rintro i lt _ heap _ ⟨⟨cells, live, atRow⟩, frame, rfl⟩
      have idx : (UInt32.ofNat i).toNat = i :=
        UInt32.toNat_ofNat_of_lt (Nat.lt_trans lt (ρ (.there .here)).toNat_lt)
      have off := ok.base (UInt32.ofNat i) (by rwa [idx])
      rw [idx] at off
      have cap := ok.space
      have bound : 5*i + 5 ≤ (ρ .here).size.toNat := by omega
      sys_wp
      apply (writeSpec cells own (5*i) Bucket.empty.image p).use
      · exact ⟨live, off, bound, rfl⟩
      rintro _ after events ⟨stored, other, rfl⟩
      refine ⟨⟨_, stored, ?_⟩, frame.trans other, rfl⟩
      intro j hj
      by_cases same : j = i
      · subst j; exact replace_at
      exact (atRow j (by omega)).other same
    · rintro _ _ _ ⟨data, frame, rfl⟩
      exact ⟨⟨ok, fun _ _ => trivial, by simp [Located, emptyRows, Bucket.lookup], data⟩, frame, rfl⟩

end
end Sys.Hash
