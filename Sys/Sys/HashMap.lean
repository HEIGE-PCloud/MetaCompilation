module
public import Sys.HashTable

/-! Public map operations. The logical map covers the full UInt32 key
and value space. The owned bit belongs to the caller and is preserved. -/
open MetaCompilation.Runtime

namespace Sys.Hash
open Sys.Storage
@[expose] public section

def Models (t : Handle) (h : Heap) (own : Bool) (m : Map) :=
  ∃ rows, Rep t h own rows ∧ lookup rows t.2 = m

def update (m : Map) (k : UInt32) (v : Option UInt32) : Map :=
  fun j => if j = k then v else m j

def Full (n : UInt32) (m : Map) (k : UInt32) :=
  m k = none ∧ ∃ a d, a ≠ d ∧ index n a = index n k ∧ index n d = index n k ∧
    m a ≠ none ∧ m d ≠ none

def get? := sys% (t : Table, key : UInt32) do
  let pair ← call loadRow t key
  let row := snd pair
  call find row key

def put := sys% (t : Table, key : UInt32, value : UInt32) do
  let pair ← call loadRow t key
  let pos := fst pair
  let row := snd pair
  let result ← call insert row key value
  match result with
  | none => return false
  | some changed =>
    call saveRow t pos changed
    return true

def erase := sys% (t : Table, key : UInt32) do
  let pair ← call loadRow t key
  let pos := fst pair
  let row := snd pair
  let changed ← call remove row key
  call saveRow t pos changed

theorem Located.update {b c : Bucket}
    (old : Located n (index n key) b)
    (changed : ∀ j, c.lookup j = if j = key then result else b.lookup j) :
    Located n (index n key) c := by
  intro j live
  by_cases eq : j = key
  · rw [eq]
  exact old j (by rwa [changed, ite_eq_right eq] at live)

theorem Rep.full {t : Handle} {rows : Rows} (rep : Rep t h own rows)
    (miss : (rows (index t.2 k)).put k v = none) : Full t.2 (lookup rows t.2) k := by
  obtain ⟨a, x, d, y, row, na, nd⟩ := Bucket.put_full miss
  have bound := rep.ready.bound k
  have good := rep.good _ bound
  have home := rep.located _ bound
  rw [row] at good home
  have ne : a ≠ d := good
  have first := home a (by simp [Bucket.lookup])
  have second := home d (by simp [Bucket.lookup, Ne.symm ne])
  refine ⟨?_, a, d, ne, first, second, ?_, ?_⟩ <;>
    simp [lookup, first, second, row, Bucket.lookup, na, nd, Ne.symm ne]

def getSpec (m : Map) (own : Bool) (p : Policy) : Contract get? p where
  pre := fun ρ h _ => Models (ρ .here) h own m
  post := fun ρ h hist result after events =>
    result = Representation.pack (m (ρ (.there .here))) ∧ after = h ∧ events = hist
  correct := by
    rintro ρ h hist ⟨rows, rep, rfl⟩
    unfold get?
    sys_wp
    apply (loadSpec rows own p).use
    · exact rep
    rintro pair _ _ ⟨rfl, rfl, _, row⟩
    apply (findSpec (rows (index (ρ .here).2 (ρ (.there .here)))) p).use
    · exact row
    exact fun _ _ _ => id

def putSpec (m : Map) (own : Bool) (p : Policy) : Contract put p where
  pre := fun ρ h _ => Models (ρ .here) h own m
  post := fun ρ h hist success after events =>
    let t := ρ .here
    let k := ρ (.there .here)
    let v := ρ (.there (.there .here))
    Storage.Frame t.1 h after ∧ events = hist ∧
      if success then Models t after own (update m k (some v)) else after = h ∧ Full t.2 m k
  correct := by
    rintro ρ h hist ⟨rows, rep, rfl⟩
    let t := ρ .here
    let k := ρ (.there .here)
    let v := ρ (.there (.there .here))
    let i := index t.2 k
    have bound := rep.ready.bound k
    unfold put Program.matchOption
    sys_wp
    apply (loadSpec rows own p).use
    · exact rep
    rintro pair _ _ ⟨rfl, rfl, off, row⟩
    apply (insertSpec (rows i) p).use
    · exact row
    rintro result _ _ ⟨out, rfl, rfl⟩
    change result = Representation.pack ((rows i).put k v) at out
    cases e : (rows i).put k v with
    | none =>
      rw [e] at out
      subst result
      exact .inl ⟨rfl, Storage.Frame.refl _ _, rfl, rfl, rep.full e⟩
    | some b =>
      rw [e] at out
      subst result
      obtain ⟨good, changed⟩ := Bucket.put_ok (rep.good _ bound) e
      refine .inr ⟨rfl, ?_⟩
      apply (saveSpec rows own i b p).use
      · exact ⟨rep, bound, off, rfl, good, (rep.located _ bound).update changed⟩
      rintro _ after _ ⟨saved, frame, rfl⟩
      exact ⟨frame, rfl, _, saved, lookup_set changed⟩

def eraseSpec (m : Map) (own : Bool) (p : Policy) : Contract erase p where
  pre := fun ρ h _ => Models (ρ .here) h own m
  post := fun ρ h hist _ after events =>
    Models (ρ .here) after own (update m (ρ (.there .here)) none) ∧
      Storage.Frame (ρ .here).1 h after ∧ events = hist
  correct := by
    rintro ρ h hist ⟨rows, rep, rfl⟩
    let k := ρ (.there .here)
    let i := index (ρ .here).2 k
    have bound := rep.ready.bound k
    unfold erase
    sys_wp
    apply (loadSpec rows own p).use
    · exact rep
    rintro pair _ _ ⟨rfl, rfl, off, row⟩
    apply (removeSpec (rows i) p).use
    · exact row
    rintro b _ _ ⟨result, rfl, rfl⟩
    obtain ⟨good, changed⟩ := Bucket.erase_ok (rep.good _ bound) k
    apply (saveSpec rows own i ((rows i).erase k) p).use
    · exact ⟨rep, bound, off, result, good, (rep.located _ bound).update changed⟩
    rintro _ after _ ⟨saved, frame, rfl⟩
    exact ⟨⟨_, saved, lookup_set changed⟩, frame, rfl⟩

theorem At.unique {a b : Bucket} (left : At f p a.image) (right : At f p b.image) : a = b := by
  have used := UInt32.toBitVec_inj.mp (Option.some.inj (left.used.symm.trans right.used))
  have k := UInt32.toBitVec_inj.mp (Option.some.inj (left.k.symm.trans right.k))
  have x := UInt32.toBitVec_inj.mp (Option.some.inj (left.x.symm.trans right.x))
  have l := UInt32.toBitVec_inj.mp (Option.some.inj (left.l.symm.trans right.l))
  have y := UInt32.toBitVec_inj.mp (Option.some.inj (left.y.symm.trans right.y))
  cases a <;> cases b <;> simp [Bucket.image] at used k x l y ⊢ <;> grind

/-- A concrete table determines a unique extensional map. Unused rows of
the mathematical function outside the storage bound never affect lookup. -/
theorem Models.unique (left : Models t h own m) (right : Models t h other m') :
    own = other ∧ m = m' := by
  obtain ⟨rows, a, rfl⟩ := left
  obtain ⟨more, b, rfl⟩ := right
  obtain ⟨f, raw, contents⟩ := a.data
  obtain ⟨g, raw', contents'⟩ := b.data
  obtain ⟨rfl, rfl⟩ := raw.unique raw'
  refine ⟨rfl, ?_⟩
  funext k
  have bound := a.ready.bound k
  unfold lookup
  rw [(contents _ bound).unique (contents' _ bound)]

end
end Sys.Hash
