module
public import Sys.Vector

/-! Bundle a vector's backing allocation and logical length. The invariant
connects this runtime handle to a list and ownership of its initialized prefix. -/
open MetaCompilation.Runtime

namespace Sys.Vec
@[expose] public section

structure Handle where
  storage : Slice
  count : UInt32
  deriving Representation

namespace Handle

def Models (v : Value (reprTy Handle)) (h : Heap) (xs : List UInt32) :=
  Owns v.1 h xs ∧ v.2.toNat = xs.length

def create := sys% (capacity : UInt32) do
  let buffer ← call Vec.make capacity
  return make Handle.mk buffer 0

def append := sys% (v : Handle, x : UInt32) do
  let s := field Handle.storage v
  let n := field Handle.count v
  let buffer ← call Vec.push s n x
  return make Handle.mk buffer (n + 1)

def get? := sys% (v : Handle, i : UInt32) do
  if i < field Handle.count v then
    let s := field Handle.storage v
    let x ← call Vec.atIndex s i
    return some x
  else
    return none UInt32

def destroy := sys% (v : Handle) do
  let s := field Handle.storage v
  call Vec.dispose s


def createSpec (t : IndexWidth) : Contract create (allocator t) where
  pre := fun ρ _ _ => 4 * (ρ .here).toNat < t.limit
  post := fun ρ h hist v h' events =>
    Models v h' [] ∧ v.1 = fresh h (ρ .here) ∧
    h' = h.push (some (buffer (ρ .here) [])) ∧ events = ⟨.allocate (ρ .here), true⟩ :: hist
  correct := by
    intro ρ h hist bound
    unfold create Handle.mk.sysBuild
    sys_wp
    apply (makeSpec t).use
    · exact bound
    rintro v h' events ⟨identity, own, after, log⟩
    exact ⟨⟨own, rfl⟩, identity, after, log⟩

def appendSpec (xs : List UInt32) (t : IndexWidth) : Contract append (allocator t) where
  pre := fun ρ h _ => Models (ρ .here) h xs ∧
    (xs.length = (ρ .here).1.size.toNat → CanGrow t xs.length)
  post := fun ρ h hist v h' events =>
    Models v h' (xs ++ [ρ (.there .here)]) ∧ Change (ρ .here).1 h hist v.1 h' events
  correct := by
    rintro ρ h hist ⟨⟨own, len⟩, bound⟩
    unfold append Handle.mk.sysBuild Handle.storage.sysField Handle.count.sysField
    sys_wp
    apply (pushSpec xs t).use
    · exact ⟨own, len, bound⟩
    rintro s h' events ⟨new, change⟩
    refine ⟨⟨new, ?_⟩, change⟩
    have space := new.1
    rw [List.length_append, List.length_singleton] at space ⊢
    let count : UInt32 := (ρ .here).2
    change (count + 1).toNat = _
    change count.toNat = _ at len
    rw [UInt32.toNat_add, len, Nat.mod_eq_of_lt]
    · rfl
    · exact Nat.lt_of_le_of_lt space s.size.toNat_lt

def getSpec (xs : List UInt32) (p : Policy) : Contract get? p where
  pre := fun ρ h _ => Models (ρ .here) h xs
  post := fun ρ h hist result h' events =>
    h' = h ∧ events = hist ∧ result = Representation.pack xs[(ρ (.there .here)).toNat]?
  correct := by
    rintro ρ h hist ⟨own, len⟩
    unfold get? Handle.count.sysField Handle.storage.sysField Expr.someE Expr.noneE
    sys_wp
    constructor
    · intro inside
      have hi : (ρ (.there .here)).toNat < xs.length := by
        rw [← len]
        exact UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true inside)
      apply (atSpec xs p).use
      · exact ⟨own, hi⟩
      rintro x _ _ ⟨read, rfl, rfl⟩
      change xs[(ρ (.there .here)).toNat]? = some x at read
      rw [read]
      exact ⟨rfl, rfl, rfl⟩
    · intro outside
      have hi : xs.length ≤ (ρ (.there .here)).toNat := by
        rw [← len]
        exact UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp (of_decide_eq_false outside))
      rw [List.getElem?_eq_none hi]
      rfl

def destroySpec (xs : List UInt32) (p : Policy) : Contract destroy p where
  pre := fun ρ h _ => Models (ρ .here) h xs
  post := fun ρ h hist _ h' events =>
    h' = dropBuffer (ρ .here).1 h ∧ h'[(ρ .here).1.base.id]? = some none ∧ events = hist
  correct := by
    rintro ρ h hist ⟨own, _⟩
    unfold destroy Handle.storage.sysField
    sys_wp
    apply (disposeSpec xs p).use
    · exact own
    exact fun _ _ _ => id

end Handle
end
end Sys.Vec
