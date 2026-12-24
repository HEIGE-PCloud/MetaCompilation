import Sys.Syntax
import Sys.Target.MLIR.CLI
import Sys.VCGen

/-! Run with `./Sys/Example/run WordCount "one  two three"` or pipe text to the binary.
A word is a maximal run of bytes above ASCII space. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR

def wordCount := sys% (text : Slice) do
  let mut gap := true
  let mut count := 0
  for ch in text do
    if ch < 33 then
      gap := true
    else
      if gap then
        count := count + 1
      gap := false
  return count

-- The specification counts transitions from a gap into a word.
def step (state : UInt32 × Bool) (ch : UInt32) : UInt32 × Bool :=
  if ch < 33 then (state.1, true)
  else (if state.2 then state.1 + 1 else state.1, false)

def scan (xs : List UInt32) := xs.foldl step (0, true)

def spec : Contract wordCount Policy.unrestricted where
  pre := fun ρ h _ => ∃ xs, (ρ .here).Models h xs
  post := fun ρ h hist result after events =>
    after = h ∧ events = hist ∧ ∀ xs, (ρ .here).Models h xs → result = (scan xs).1
  correct := by
    rintro ρ h hist ⟨xs, rep⟩
    unfold wordCount Program.assign
    sys_scan rep with scan <;> grind [scan, step]

def main : IO Unit :=
  IO.println (CLI.text (compile .p64 spec.certify))
