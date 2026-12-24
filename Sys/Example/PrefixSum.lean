import Sys.Syntax
import Sys.Target.MLIR.CLI
import Sys.VCGen

/-! Run with `./Sys/Example/run PrefixSum 3 1 4 1 5` to get `3 4 8 9 14`. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR

def prefixSum := sys% (data : Slice) do
  let n ← length data
  let mut total := 0
  for i in [:n] do
    let x ← get data i
    total := total + x
    set data i total

-- Each result is the sum of the original inputs up to that point, modulo 2^32.
def sumFirst (xs : List UInt32) (n : Nat) := (xs.take n).foldl (· + ·) 0

-- During the scan, the unvisited suffix still contains the original input.
def progress (s : Slice) (xs : List UInt32) (n : Nat) (heap : Heap) :=
  ∃ ys, s.Models heap ys ∧ ∀ j, j < xs.length →
    ys[j]? = if j < n then some (sumFirst xs (j + 1)) else xs[j]?

def spec : Contract prefixSum Policy.unrestricted where
  pre := fun ρ h _ => ∃ xs, (ρ .here).Models h xs
  post := fun ρ h hist _ after events =>
    events = hist ∧ ∀ xs, (ρ .here).Models h xs → progress (ρ .here) xs xs.length after
  correct := by
    rintro ρ h hist ⟨xs, input⟩
    unfold prefixSum Program.assign
    sys_vcgen using input
    sys_loop (fun i total heap trace =>
      total = sumFirst xs i ∧ trace = hist ∧ progress (ρ .here) xs i heap)
    · exact ⟨rfl, rfl, xs, input, by simp⟩
    · rintro i hi _ heap _ ⟨rfl, rfl, ys, current, entries⟩
      sys_vcgen using current
      sys_slice current
      intro after updated
      refine ⟨?_, _, updated, ?_⟩ <;> grind [sumFirst]
    · rintro _ after _ ⟨_, rfl, done⟩
      grind

def main : IO Unit :=
  IO.println (CLI.inplace (compile .p64 spec.certify))
