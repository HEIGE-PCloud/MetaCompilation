module
public import Sys.WordLayout

open MetaCompilation.Runtime

namespace Sys.WordLayout
open Sys.Storage
@[expose] public section

theorem load_ok (l : WordLayout t) (x : Value t) (ρ : Env [.slice, .u32])
    {Q : Post (Value t)} (ready : l.Holds (ρ .here) (ρ (.there .here)) x h)
    (next : Q x h hist) : (l.load.denote ρ).Triple p h hist Q := by
  induction l generalizing ρ h hist with
  | integer k words ih =>
    simp only [load]
    sys_wp
    apply ih (k.codec.encode x)
    · exact ready
    rw [k.codec.join_eval _ _ x rfl]
    exact next
  | unit => cases x; exact triple_pure next
  | word =>
    obtain ⟨lt, _, _, raw, ok⟩ := ready
    simp only [load]
    sys_wp
    exact ⟨_, _, raw.load _ rfl lt ok, next⟩
  | flag =>
    obtain ⟨lt, _, _, raw, ok⟩ := ready
    simp only [load]
    sys_wp
    refine ⟨_, _, raw.load _ rfl lt ok, ?_⟩
    cases x <;> exact next
  | pair l r left right =>
    obtain ⟨lt, own, f, raw, ok⟩ := ready
    simp only [width] at lt
    let i := ρ (.there .here)
    let s := ρ .here
    have lo : i.toNat + l.width ≤ s.size.toNat := by unfold i s; omega
    have pos := advance_exact lo
    have rest : r.Holds s (i + UInt32.ofNat l.width) x.2 h := by
      unfold Holds
      rw [pos]
      exact ⟨by unfold i s; omega, own, f, raw, ok.2⟩
    simp only [load]
    sys_wp
    apply left x.1
    · exact ⟨lo, own, f, raw, ok.1⟩
    apply triple_pure
    apply right x.2
    · exact rest
    exact next

def loadSpec (l : WordLayout t) (x : Value t) (p : Policy) : Contract l.load p where
  pre := fun ρ h _ => l.Holds (ρ .here) (ρ (.there .here)) x h
  post := fun _ h hist y h' events => y = x ∧ h' = h ∧ events = hist
  correct := fun ρ _ _ ready => l.load_ok x ρ ready ⟨rfl, rfl, rfl⟩

structure Updated (l : WordLayout t) (s : Slice) (i : UInt32) (x : Value t)
    (h after : Heap) (own : Bool) (f : Cells) : Prop where
  frame : Storage.Frame s h after
  cells : ∃ g, Raw s after own g ∧ l.Encoded x g i.toNat ∧ Outside f g i.toNat l.width

theorem Updated.join {l : WordLayout a} {r : WordLayout b} {s : Slice} {i : UInt32}
    {x : Value (.prod a b)} (pos : (i + UInt32.ofNat l.width).toNat = i.toNat + l.width)
    (first : Storage.Frame s h mid) (ok : l.Encoded x.1 g i.toNat)
    (kept : Outside f g i.toNat l.width)
    (second : r.Updated s (i + UInt32.ofNat l.width) x.2 mid after own g) :
    (l.pair r).Updated s i x h after own f := by
  obtain ⟨frame, cells, live, encoded, outside⟩ := second
  rw [pos] at encoded outside
  refine ⟨first.trans frame, _, live, ⟨ok.stable ?_, encoded⟩, ?_⟩
  · exact fun j _ hi => outside j (.inl hi)
  · intro j hj
    simp only [width] at hj
    exact (outside j (by omega)).trans (kept j (by omega))

theorem outside_one (f : Cells) (i : Nat) (x : UInt32) :
    Outside f (Cells.write f i x) i 1 :=
  fun _ hj => ite_eq_right (by omega)

theorem store_ok (l : WordLayout t) (ρ : Env [.slice, .u32, t]) {Q : Post Unit}
    (space : (ρ (.there .here)).toNat + l.width ≤ (ρ .here).size.toNat)
    (raw : Raw (ρ .here) h own f)
    (next : ∀ after, l.Updated (ρ .here) (ρ (.there .here)) (ρ (.there (.there .here))) h after own f →
      Q () after hist) : (l.store.denote ρ).Triple p h hist Q := by
  induction l generalizing h f Q with
  | integer k words ih =>
    simp only [store]
    sys_wp
    apply ih
    · exact space
    · exact raw
    intro after written
    rw [k.codec.split_eval] at written
    apply next
    exact ⟨written.frame, written.cells⟩
  | unit => exact triple_pure (next h ⟨.refl _ _, f, raw, trivial, fun _ _ => rfl⟩)
  | word =>
    obtain ⟨_, ok, live, change⟩ := raw.write (ρ (.there .here)) (ρ (.there (.there .here))) rfl space
    simp only [store]
    sys_wp
    exact ⟨_, ok, next _ ⟨change, _, live, ite_eq_left rfl, outside_one _ _ _⟩⟩
  | flag =>
    simp only [store]
    sys_wp
    constructor
    · intro yes
      obtain ⟨_, ok, live, change⟩ := raw.write (ρ (.there .here)) 1 rfl space
      refine ⟨_, ok, next _ ⟨change, _, live, ?_, outside_one _ _ _⟩⟩
      simp only [Encoded, yes, ite_true, Cells.write]
      rfl
    · intro no
      obtain ⟨_, ok, live, change⟩ := raw.write (ρ (.there .here)) 0 rfl space
      refine ⟨_, ok, next _ ⟨change, _, live, ?_, outside_one _ _ _⟩⟩
      simp only [Encoded, no, Bool.false_eq_true, ite_false, Cells.write]
      rfl
  | pair l r left right =>
    simp only [width] at space
    have lo : (ρ (.there .here)).toNat + l.width ≤ (ρ .here).size.toNat := by omega
    have pos := advance_exact lo
    simp only [store]
    sys_wp
    apply left
    · exact lo
    · exact raw
    rintro mid ⟨frame, g, live, ok, kept⟩
    apply triple_pure
    apply right
    · change (ρ (.there .here) + UInt32.ofNat l.width).toNat + r.width ≤ (ρ .here).size.toNat
      rw [pos]
      omega
    · exact live
    intro after updated
    exact next after (Updated.join pos frame ok kept updated)

def storeSpec (l : WordLayout t) (own : Bool) (f : Cells) (p : Policy) : Contract l.store p where
  pre := fun ρ h _ => (ρ (.there .here)).toNat + l.width ≤ (ρ .here).size.toNat ∧ Raw (ρ .here) h own f
  post := fun ρ h hist _ after events =>
    l.Updated (ρ .here) (ρ (.there .here)) (ρ (.there (.there .here))) h after own f ∧
    events = hist
  correct := fun ρ _ _ ready => l.store_ok ρ ready.1 ready.2 fun _ ok => ⟨ok, rfl⟩

theorem Updated.holds {l : WordLayout t} {s : Slice} {i : UInt32} {x : Value t}
    (ok : l.Updated s i x h after own f) (space : i.toNat + l.width ≤ s.size.toNat) :
    l.Holds s i x after := by
  obtain ⟨g, live, encoded, _⟩ := ok.cells
  exact ⟨space, own, g, live, encoded⟩

/-- A successful typed store can be read back as the original Lean value. -/
theorem load_after_store {α : Type} [r : Representation α] {l : WordLayout (reprTy α)}
    {s : Slice} {i : UInt32} {x : α} (p : Policy)
    (ok : l.Updated s i (r.pack x) h after own f)
    (space : i.toNat + l.width ≤ s.size.toNat) :
    (l.load.denote (Env.push (Env.push Env.empty i) s)).Triple p after hist
      (fun y final events => r.decode y = some x ∧ final = after ∧ events = hist) :=
  l.load_ok (r.pack x) _ (ok.holds space) ⟨r.roundtrip x, rfl, rfl⟩

end
end Sys.WordLayout
