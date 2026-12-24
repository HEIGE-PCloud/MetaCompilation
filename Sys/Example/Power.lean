import Sys.Syntax
import Sys.Target.MLIR.CLI
import Sys.VCGen

/-! Run `./Sys/Example/run Power 3 10` to get 59049. Arithmetic wraps at 32 bits. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR
open scoped Sys.WordBounds

def raiseAcc := sys% (base : UInt32, n : UInt32, acc : UInt32) decreasing n do
  if n == 0 then return acc
  if (n &&& 1) == 1 then
    return recur (base * base) (n >>> 1) (acc * base)
  return recur (base * base) (n >>> 1) acc

def power := sys% (base : UInt32, n : UInt32) do
  let one := 1
  call raiseAcc base n one

theorem square_pow (x : UInt32) (k : Nat) : (x * x) ^ k = x ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [UInt32.pow_succ, ih, Nat.mul_succ, UInt32.pow_succ,
      UInt32.pow_succ, UInt32.mul_assoc]

theorem power_step (x n acc : UInt32) :
    (if n &&& 1 = 1 then acc * x else acc) * (x * x) ^ (n.toNat >>> 1) =
      acc * x ^ n.toNat := by
  have odd : n &&& 1 = 1 ↔ n.toNat % 2 = 1 := by
    rw [← UInt32.toNat_inj, UInt32.toNat_and]
    simp [Nat.and_one_is_mod]
  simp only [square_pow, Nat.shiftRight_eq_div_pow, odd]
  change (if n.toNat % 2 = 1 then acc * x else acc) * x ^ (2 * (n.toNat / 2)) = _
  split
  · conv => rhs; rw [show n.toNat = 2 * (n.toNat / 2) + 1 by omega, UInt32.pow_succ]
    rw [UInt32.mul_assoc, UInt32.mul_comm x]
  · rw [show 2 * (n.toNat / 2) = n.toNat by omega]

local grind_pattern power_step => acc * x ^ n.toNat, n &&& 1

def spec : Contract power Policy.unrestricted where
  pre := fun _ _ _ => True
  post := fun ρ h hist result after events =>
    result = ρ .here ^ (ρ (.there .here)).toNat ∧ after = h ∧ events = hist
  correct := by
    intro ρ h hist _
    simp only [power, Program.denote, Expr.eval, Args.eval, Env.push, pure_bind]
    unfold raiseAcc
    sys_tailrec (fun (s : UInt32 × UInt32 × UInt32) =>
      s.2.2 * s.1 ^ s.2.1.toNat = ρ .here ^ (ρ (.there .here)).toNat)
      decreasing (fun s => s.2.1.toNat)
    · simp_all
    all_goals grind

def main : IO Unit :=
  IO.println (CLI.pair (compile .p64 spec.certify))
