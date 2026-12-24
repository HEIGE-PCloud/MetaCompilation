module
public import Sys.Function
public import Sys.Storage
public import Sys.Automation

/-! A fixed-length array is a slice with a checked extent. Its proof
erases. A load also requires evidence of initialized, live storage. -/
open MetaCompilation.Runtime

namespace Sys
@[expose] public section

structure WordArray (n : UInt32) where
  data : Slice
  size : data.size = n

namespace WordArray
open Storage
variable {n : UInt32}

@[reducible] instance : Representation (WordArray n) where
  shape := .slice
  pack a := a.data
  decode s := if eq : s.size = n then some ⟨s, eq⟩ else none
  roundtrip a := by simp [a.size]
  canonical s a eq := by split at eq <;> cases eq; rfl

def Models (s : Slice) (h : Heap) (xs : Fin n.toNat → UInt32) :=
  s.Models h (List.ofFn xs)

theorem Models.size {xs : Fin n.toNat → UInt32} (ok : Models s h xs) : s.size = n :=
  UInt32.toNat_inj.mp (by simpa using ok.1)

def atIndex (i : Fin n.toNat) : Program [reprTy (WordArray n)] .u32 :=
  .get (.var .here) (.const (UInt32.ofNat i.val))

def atSpec (xs : Fin n.toNat → UInt32) (i : Fin n.toNat) (p : Policy) :
    Contract (atIndex i) p where
  pre := fun ρ h _ => Models (ρ .here) h xs
  post := fun _ h hist x h' events => x = xs i ∧ h' = h ∧ events = hist
  correct := by
    intro ρ h hist ok
    unfold atIndex
    sys_wp
    have eq : (UInt32.ofNat i.val).toNat = i.val :=
      UInt32.toNat_ofNat_of_lt (Nat.lt_trans i.isLt n.toNat_lt)
    unfold Models at ok
    refine ⟨_, ok.load _ (by rw [eq, List.length_ofFn]; exact i.isLt), ?_⟩
    simp [eq]

/-- Specialize the array length and the typed callback before lowering. -/
def tabulate (n : UInt32) (f : PureFn UInt32 UInt32) :=
  let element := f.program
  let body := sys% (i : UInt32, unused : Unit, a : WordArray n) do
    let x ← call element i
    a.set i x
  Program.fold (.const n) .unit body

def tabulateSpec (n : UInt32) (fn : PureFn UInt32 UInt32) (own : Bool) (p : Policy) :
    Contract (tabulate n fn) p where
  pre := fun ρ h _ => (ρ .here).size = n ∧ ∃ f, Raw (ρ .here) h own f
  post := fun ρ h hist _ after events =>
    Models (ρ .here) after (fun i : Fin n.toNat => fn.model (UInt32.ofNat i.val)) ∧
    (∃ f, Raw (ρ .here) after own f) ∧ Storage.Frame (ρ .here) h after ∧ events = hist
  correct := by
    rintro ρ h hist ⟨size, f, raw⟩
    unfold tabulate
    sys_wp
    sys_loop (fun i _ heap events =>
      Storage.Frame (ρ .here) h heap ∧ events = hist ∧ ∃ cells,
        Raw (ρ .here) heap own cells ∧ ∀ j, j < i →
          cells j = some (fn.model (UInt32.ofNat j)).toBitVec)
    · exact ⟨.refl _ _, rfl, f, raw, by simp⟩
    · rintro i lt _ heap _ ⟨frame, rfl, cells, live, prev⟩
      have index : (UInt32.ofNat i).toNat = i :=
        UInt32.toNat_ofNat_of_lt (Nat.lt_trans lt n.toNat_lt)
      sys_wp
      apply (fn.spec (UInt32.ofNat i) p).use
      · rfl
      rintro x _ _ ⟨rfl, rfl, rfl⟩
      obtain ⟨_, store, updated, changed⟩ :=
        live.write _ (fn.model (UInt32.ofNat i)) index (by rwa [size])
      refine ⟨_, store, frame.trans changed, rfl, _, updated, ?_⟩
      intro j hj
      by_cases same : j = i
      · subst j; exact ite_eq_left rfl
      exact (ite_eq_right same).trans (prev j (by omega))
    · rintro _ after _ ⟨frame, rfl, cells, live, values⟩
      refine ⟨⟨by simp [size], _, live, rfl, ?_⟩, ⟨_, live⟩, frame, rfl⟩
      intro i hi
      simp only [List.length_ofFn] at hi
      simp [List.getElem_ofFn, values i hi]

end WordArray
end
end Sys
