module

public import MLIR.Sys.Syntax
public import MLIR.Sys.Compile
public import MLIR.Sys.Automation
public import MLIR.Sys.VCGen

/-! A 32-bit page table with 4 KiB pages. The low two bits indicate
present and user-accessible. Physical frame zero is reserved, making
zero an unambiguous failure result for a user read. -/
namespace MLIR.Sys.VM
@[expose] public section

theorem offset_nat (x : UInt32) : (x &&& 4095).toNat = x.toNat % 4096 := by
  rw [UInt32.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 12

theorem permission_nat (x : UInt32) : (x &&& 3).toNat = x.toNat % 4 := by
  rw [UInt32.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 2

theorem permitted (x : UInt32) : x &&& 3 = 3 ↔ x.toNat % 4 = 3 := by
  rw [← UInt32.toNat_inj, permission_nat]
  rfl

def mapping (addr entry : Nat) : Nat :=
  if entry % 4 = 3 ∧ 0 < entry / 4096 then
    entry / 4096 * 4096 + addr % 4096
  else 0

def translate := sys% (addr : UInt32, entry : UInt32) do
  if (entry &&& 3) == 3 then
    let base := entry - (entry &&& 4095)
    if base == 0 then return 0
    return base + (addr &&& 4095)
  return 0

theorem base_nat (x : UInt32) :
    (x - (x &&& 4095)).toNat = x.toNat / 4096 * 4096 := by
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [offset_nat]; omega)), offset_nat]
  omega

theorem base_zero (x : UInt32) : x - (x &&& 4095) = 0 ↔ x.toNat / 4096 = 0 := by
  rw [← UInt32.toNat_inj, base_nat, UInt32.toNat_zero]
  omega

scoped grind_pattern permitted => x &&& 3
scoped grind_pattern base_zero => x - (x &&& 4095)
scoped grind_pattern base_nat => (x - (x &&& 4095)).toNat
scoped grind_pattern offset_nat => (x &&& 4095).toNat

def translateSpec : Contract translate Policy.unrestricted where
  pre := fun _ _ _ => True
  post := fun ρ h hist x after events =>
    x.toNat = mapping (ρ .here).toNat (ρ (.there .here)).toNat ∧
    after = h ∧ events = hist
  correct := by
    intro ρ h hist _
    unfold translate
    sys_vcgen <;> grind [mapping]

theorem mapping_frame {addr entry : Nat} (access : mapping addr entry ≠ 0) :
    entry % 4 = 3 ∧ mapping addr entry / 4096 = entry / 4096 ∧
    mapping addr entry % 4096 = addr % 4096 := by
  unfold mapping at *
  split at access <;> simp_all <;> omega

def lookup := sys% (table : Slice, addr : UInt32) do
  let n ← length table
  let page := addr >>> 12
  if page < n then
    let entry ← get table page
    call translate addr entry
  else
    return 0

def resolve (table : List UInt32) (addr : UInt32) :=
  mapping addr.toNat (table[addr.toNat / 4096]?.getD 0).toNat

theorem page_nat (addr : UInt32) : (addr >>> 12).toNat = addr.toNat / 4096 := by
  rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

scoped grind_pattern page_nat => (addr >>> 12).toNat

def lookupSpec (table : List UInt32) : Contract lookup Policy.unrestricted where
  pre := fun ρ h _ => (ρ .here).Models h table
  post := fun ρ h hist x after events =>
    x.toNat = resolve table (ρ (.there .here)) ∧ after = h ∧ events = hist
  correct := by
    intro ρ h hist rep
    unfold lookup
    sys_wp
    sys_slice rep
    let addr : UInt32 := ρ (.there .here)
    constructor
    · intro hit
      have bound : (addr >>> 12).toNat < table.length := by grind
      refine ⟨_, _, rep.load _ bound, ?_⟩
      apply translateSpec.use trivial
      intro x after events post
      unfold resolve
      rw [← page_nat addr, List.getElem?_eq_getElem bound]
      exact post
    · intro miss
      have bound : table.length ≤ addr.toNat / 4096 := by
        rw [← page_nat]
        grind
      unfold resolve
      rw [List.getElem?_eq_none bound]
      exact ⟨by simp [mapping], rfl⟩

def compiled (t : SSA.Target) := Sys.compile t (Contract.snapshots lookupSpec).certify

end
end MLIR.Sys.VM
