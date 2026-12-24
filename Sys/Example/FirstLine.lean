import Sys.Syntax
import Sys.Target.MLIR.CLI
import Sys.VCGen

/-! Run `printf 'hello\nthere' | ./Sys/Example/run FirstLine` to get 5.
Count the bytes before the first LF, or all bytes if LF is absent. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR

def firstLine := sys% (text : Slice) do
  let n ← length text
  for i in [:n] do
    let ch ← get text i
    if ch == 10 then return i
  return n

def spec : Contract firstLine Policy.unrestricted where
  pre := fun ρ h _ => ∃ xs, (ρ .here).Models h xs
  post := fun ρ h hist result after events =>
    after = h ∧ events = hist ∧
      ∀ xs, (ρ .here).Models h xs → result.toNat = xs.findIdx (· == 10)
  correct := by
    rintro ρ h hist ⟨xs, rep⟩
    unfold firstLine
    sys_find rep with (· == 10)

def main : IO Unit :=
  IO.println (CLI.text (compile .p64 spec.certify))
