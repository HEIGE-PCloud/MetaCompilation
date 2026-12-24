module

public import MLIR.Sys.Atomic
public import MLIR.Sys.Queue
public import MLIR.Sys.Syntax
public import MLIR.Sys.Compile

/-! One bounded attempt per call. The producer and consumer keep their
own cursors and advance only on success. The consumer owns its output. -/
namespace MLIR.Sys.Queue
@[expose] public section

def tryPush := sys% (flags : Slice, data : Slice, i : UInt32, x : UInt32) do
  let flag ← atomicOr flags i 0
  if flag == 0 then
    set data i x
    let old ← atomicSwap flags i 1
    return 1
  return 0

def tryPop := sys% (flags : Slice, data : Slice, i : UInt32, dst : Slice) do
  let flag ← atomicOr flags i 0
  if flag == 1 then
    let x ← get data i
    set dst 0 x
    let old ← atomicSwap flags i 0
    return 1
  return 0

def advance := sys% (i : UInt32, n : UInt32) do
  let j := i + 1
  if j == n then return 0
  return j

def pushSpec (fs ds : List UInt32) : Contract tryPush Policy.unrestricted where
  pre := fun ρ h _ =>
    (ρ .here).Models h fs ∧ (ρ (.there .here)).Models h ds ∧
    (ρ .here).base.id ≠ (ρ (.there .here)).base.id ∧
    (ρ (.there (.there .here))).toNat < fs.length ∧ fs.length = ds.length
  post := fun ρ _ hist result after events =>
    let f := ρ .here
    let d := ρ (.there .here)
    let j := (ρ (.there (.there .here))).toNat
    let x := ρ (.there (.there (.there .here)))
    events = hist ∧
      if fs[j]? = some 0 then
        result = 1 ∧ f.Models after (fs.set j 1) ∧ d.Models after (ds.set j x)
      else result = 0 ∧ f.Models after fs ∧ d.Models after ds
  correct := by
    rintro ρ h hist ⟨flags, data, apart, hi, len⟩
    unfold tryPush
    sys_wp
    let i : UInt32 := ρ (.there (.there .here))
    let x : UInt32 := ρ (.there (.there (.there .here)))
    obtain ⟨mid, probe, flags', keep⟩ := flags.probe i hi
    have data' := data.frame keep apart
    refine ⟨_, mid, probe, ?_, ?_⟩
    · intro free
      obtain ⟨heap, stored, updated, _, _, frame⟩ := data'.store i x (by rwa [← len])
      obtain ⟨after, publish, full, unchanged⟩ :=
        (flags'.frame frame apart.symm).exchange i 1 hi
      exact ⟨heap, stored, _, after, publish, by grind, full, updated.frame unchanged apart⟩
    · exact fun busy => ⟨by grind, flags', data'⟩

def popSpec (fs ds : List UInt32) (prev : UInt32) : Contract tryPop Policy.unrestricted where
  pre := fun ρ h _ =>
    let f := ρ .here
    let d := ρ (.there .here)
    let dst := ρ (.there (.there (.there .here)))
    f.Models h fs ∧ d.Models h ds ∧ dst.Models h [prev] ∧
    f.base.id ≠ d.base.id ∧ f.base.id ≠ dst.base.id ∧ d.base.id ≠ dst.base.id ∧
    (ρ (.there (.there .here))).toNat < fs.length ∧ fs.length = ds.length
  post := fun ρ _ hist result after events =>
    let f := ρ .here
    let d := ρ (.there .here)
    let j := (ρ (.there (.there .here))).toNat
    let dst := ρ (.there (.there (.there .here)))
    events = hist ∧ d.Models after ds ∧
      if fs[j]? = some 1 then
        result = 1 ∧ f.Models after (fs.set j 0) ∧ dst.Models after [ds[j]?.getD 0]
      else result = 0 ∧ f.Models after fs ∧ dst.Models after [prev]
  correct := by
    rintro ρ h hist ⟨flags, data, out, fd, fo, dOut, hi, len⟩
    unfold tryPop
    sys_wp
    let i : UInt32 := ρ (.there (.there .here))
    have bound : i.toNat < ds.length := by rwa [← len]
    obtain ⟨mid, probe, flags', keep⟩ := flags.probe i hi
    have data' := data.frame keep fd
    have out' := out.frame keep fo
    refine ⟨_, mid, probe, ?_, ?_⟩
    · intro full
      obtain ⟨heap, stored, updated, _, _, frame⟩ := out'.store 0 ds[i.toNat] (by simp)
      obtain ⟨after, release, cleared, unchanged⟩ :=
        (flags'.frame frame fo.symm).exchange i 0 hi
      refine ⟨_, mid, data'.load i bound, heap, stored, _, after, release,
        (data'.frame frame dOut.symm).frame unchanged fd, by grind, cleared, ?_⟩
      simpa [List.getElem?_eq_getElem bound, i] using updated.frame unchanged fo
    · exact fun busy => ⟨data', by grind, flags', out'⟩

def advanceSpec : Contract advance Policy.unrestricted where
  pre := fun ρ _ _ => (ρ .here).toNat < (ρ (.there .here)).toNat
  post := fun ρ h hist result after events =>
    result.toNat = ((ρ .here).toNat + 1) % (ρ (.there .here)).toNat ∧
    after = h ∧ events = hist
  correct := by
    intro ρ h hist hi
    unfold advance
    sys_wp
    have fit : (ρ .here).toNat + 1 < 4294967296 := by
      have := (ρ (.there .here)).toNat_lt
      omega
    have next : (ρ .here + 1 : UInt32).toNat = (ρ .here).toNat + 1 := by
      simp [Nat.mod_eq_of_lt fit]
    rw [Nat.mod_eq_of_lt fit]
    constructor
    · intro wrap
      rw [← next, wrap, Nat.mod_self]
    · intro stay
      apply (Nat.mod_eq_of_lt _).symm
      have ne := mt UInt32.toNat_inj.mp stay
      rw [next] at ne
      omega

/-- A cursor satisfying the native precondition advances in lockstep with
the unbounded protocol counter, including the wrap back to slot zero. -/
theorem advance_cursor (k n : Nat) :
    (k % n + 1) % n = (k + 1) % n := Nat.mod_add_mod _ _ _

/-- Hide input snapshots at the ABI while retaining the exact relation
between the initial heap, return value and final heap. -/
def snapshots {code : Program Γ a} (spec : α → Contract code p) : Contract code p where
  pre := fun ρ h hist => ∃ x, (spec x).pre ρ h hist
  post := fun ρ h hist y h' hist' =>
    ∃ x, (spec x).pre ρ h hist ∧ (spec x).post ρ h hist y h' hist'
  correct := by
    rintro ρ h hist ⟨x, pre⟩
    exact ((spec x).correct ρ h hist pre).mono fun _ _ _ post => ⟨x, pre, post⟩

def pushCompiled (t : SSA.Target) :=
  Sys.compile t (snapshots (fun pair : List UInt32 × List UInt32 => pushSpec pair.1 pair.2)).certify

def popCompiled (t : SSA.Target) :=
  Sys.compile t (snapshots (fun triple : List UInt32 × List UInt32 × UInt32 =>
    popSpec triple.1 triple.2.1 triple.2.2)).certify

def advanceCompiled (t : SSA.Target) := Sys.compile t advanceSpec.certify

end
end MLIR.Sys.Queue
