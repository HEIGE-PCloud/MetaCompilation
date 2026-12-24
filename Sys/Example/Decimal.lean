import Sys.Syntax
import Sys.Target.MLIR.CLI
import Sys.VCGen

/-! Run with `./Sys/Example/run Decimal "1_024KiB"` to get 1024.
Skip underscores, stop at the first other non-digit and wrap at 2^32. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR

def decimal := sys% (text : Slice) do
  let mut value := 0
  for ch in text do
    if ch == 95 then continue
    if ch < 48 then break
    if 57 < ch then break
    value := value * 10 + (ch - 48)
  return value

def digit (state : Bool × UInt32) (ch : UInt32) : Bool × UInt32 :=
  if state.1 || ch == 95 then state
  else if ch < 48 ∨ 57 < ch then (true, state.2)
  else (false, state.2 * 10 + (ch - 48))

def parse (xs : List UInt32) := xs.foldl digit (false, 0)

def spec : Contract decimal Policy.unrestricted where
  pre := fun ρ h _ => ∃ xs, (ρ .here).Models h xs
  post := fun ρ h hist result after events =>
    after = h ∧ events = hist ∧ ∀ xs, (ρ .here).Models h xs → result = (parse xs).2
  correct := by
    rintro ρ h hist ⟨xs, rep⟩
    unfold decimal Program.assign
    sys_scan rep with parse <;> grind [parse, digit]

def main : IO Unit :=
  IO.println (CLI.text (compile .p64 spec.certify))
