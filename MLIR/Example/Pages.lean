import MLIR.Sys.Syntax
import MLIR.Sys.Compile
import MLIR.Sys.Automation
import MLIR.Sys.VCGen

/-! Run with `./MLIR/Example/run Pages 4097 4096`. The answer is 2. -/
open MLIR MLIR.Sys
open scoped MLIR.Sys.WordBounds

-- Round up without computing bytes + size - 1, which could overflow.
-- A zero page size returns the sentinel 0.
def pages := sys% (bytes : UInt32, size : UInt32) do
  if size == 0 then return 0
  if bytes == 0 then return 0
  let whole ← checkedDiv (bytes - 1) size
  return whole + 1

-- This specification uses unbounded natural numbers.
def needed (bytes size : Nat) : Nat :=
  if size = 0 ∨ bytes = 0 then 0 else (bytes - 1) / size + 1

def spec : Contract pages Policy.unrestricted where
  pre := fun _ _ _ => True
  post := fun ρ h hist result after events =>
    result.toNat = needed (ρ .here).toNat (ρ (.there .here)).toNat ∧
      after = h ∧ events = hist
  correct := by
    intro ρ h hist _
    unfold pages
    sys_vcgen <;> grind [needed]

def main : IO Unit :=
  IO.println ((Sys.compile .p64 spec.certify).target.emit "sys_pair")
