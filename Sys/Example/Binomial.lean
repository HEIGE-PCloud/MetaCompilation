import Sys.Syntax
import Sys.Target.MLIR.CLI
import Sys.VCGen

/-! Run `./Sys/Example/run Binomial 20 10` to get 184756.
The command accepts rows through 20 and returns zero for larger rows. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR
open scoped Sys.WordBounds

def choose := sys% (n : UInt32, k : UInt32) recursion_depth 21 : UInt32 do
  if k == 0 then return 1
  if n == 0 then return 0
  let left ← recur (n - 1) (k - 1)
  let right ← recur (n - 1) k
  return left + right

def pascal : Nat → Nat → UInt32
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => pascal n k + pascal n (k + 1)

theorem pascal_step (n k : UInt32) (hn : n ≠ 0) (hk : k ≠ 0) :
    pascal (n - 1).toNat (k - 1).toNat + pascal (n - 1).toNat k.toNat = pascal n.toNat k.toNat := by
  rw [WordBounds.pred_nat _ hn, WordBounds.pred_nat _ hk]
  have npos := mt (WordBounds.word_zero n).mp hn
  have kpos := mt (WordBounds.word_zero k).mp hk
  conv => rhs; rw [show n.toNat = (n.toNat - 1) + 1 by omega,
    show k.toNat = (k.toNat - 1) + 1 by omega, pascal]
  rw [Nat.sub_add_cancel (show 1 ≤ k.toNat by omega)]

def chooseSpec : Contract choose Policy.unrestricted where
  pre := fun ρ _ _ => (ρ .here).toNat ≤ 20
  post := fun ρ h hist result after events =>
    result = pascal (ρ .here).toNat (ρ (.there .here)).toNat ∧ after = h ∧ events = hist
  correct := by
    apply Program.recFun_correct (fun (ρ : Env [.u32, .u32]) _ _ => (ρ .here).toNat)
    · intro ρ h hist bound
      exact Nat.lt_succ_of_le bound
    intro self ρ h hist bound ih
    sys_wp
    simp only [Args.eval, Env.push]
    constructor
    · intro zero
      rw [of_decide_eq_true zero]
      exact (pascal.eq_1 _).symm
    intro hk
    have kpos := of_decide_eq_false hk
    constructor
    · intro zero
      have := mt (WordBounds.word_zero _).mp kpos
      rw [of_decide_eq_true zero,
        show (ρ (.there .here)).toNat = ((ρ (.there .here)).toNat - 1) + 1 by omega]
      rfl
    intro hn
    have npos := of_decide_eq_false hn
    sys_recur ih
    rintro left _ _ ⟨rfl, rfl, rfl⟩
    sys_recur ih
    rintro right _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨pascal_step _ _ npos kpos, rfl, rfl⟩

def binomial := sys% (n : UInt32, k : UInt32) do
  if 20 < n then return 0
  call choose n k

def spec : Contract binomial Policy.unrestricted where
  pre := fun _ _ _ => True
  post := fun ρ h hist result after events =>
    result = (if 20 < ρ .here then 0 else pascal (ρ .here).toNat (ρ (.there .here)).toNat) ∧
      after = h ∧ events = hist
  correct := by
    intro ρ h hist _
    unfold binomial
    sys_wp
    constructor
    · intro large small
      exact False.elim (Nat.not_lt_of_le (UInt32.le_iff_toNat_le.mp small)
        (UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true large)))
    · intro small
      rw [ite_eq_right (of_decide_eq_false small)]
      apply chooseSpec.use
      · have valid : ¬ (20 : UInt32) < ρ .here := of_decide_eq_false small
        rw [UInt32.lt_iff_toNat_lt] at valid
        exact Nat.le_of_not_lt valid
      exact fun _ _ _ post => post

def main : IO Unit :=
  IO.println (CLI.pair (compile .p64 spec.certify))
