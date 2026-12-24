import Sys.Syntax
import Sys.Target.MLIR.CLI
import Sys.VCGen

/-! Run `./Sys/Example/run Gcd 1071 462` to get 21. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR
open scoped Sys.WordBounds

def euclid := sys% (x : UInt32, y : UInt32) do
  let mut a := x
  let mut b := y
  while 0 < b decreasing b do
    let r ← checkedRem a b
    a := b
    b := r
  return a

theorem gcd_step (a b : Nat) : Nat.gcd b (a % b) = Nat.gcd a b := by
  rw [Nat.gcd_comm a, Nat.gcd_rec b a, Nat.gcd_comm]

local grind_pattern gcd_step => a % b

def spec : Contract euclid Policy.unrestricted where
  pre := fun _ _ _ => True
  post := fun ρ h hist result after events =>
    result.toNat = Nat.gcd (ρ .here).toNat (ρ (.there .here)).toNat ∧
      after = h ∧ events = hist
  correct := by
    intro ρ h hist _
    unfold euclid
    sys_while (fun stop (s : UInt32 × UInt32) =>
      s.2.toNat.gcd s.1.toNat = Nat.gcd (ρ .here).toNat (ρ (.there .here)).toNat ∧
      (stop → s.1 = 0)) decreasing (fun s => s.1.toNat)
    all_goals grind

def main : IO Unit :=
  IO.println (CLI.pair (compile .p64 spec.certify))
