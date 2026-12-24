import Sys.Syntax
import Sys.Target.MLIR.CLI
import Sys.VCGen

/-! Run `./Sys/Example/run Reserve 4096 64` to probe two capacities in words.
The result is the first capacity granted, or zero when neither fits. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR

def reserve := sys% (wanted : UInt32, fallback : UInt32) do
  match tryAlloc wanted with
  | none =>
    match tryAlloc fallback with
    | none => return 0
    | some buf =>
      if 0 < fallback then set buf 0 fallback
      release buf
      return fallback
  | some buf =>
    if 0 < wanted then set buf 0 wanted
    release buf
    return wanted

def grantedSize (n : UInt32) (h : Heap) (hist : History) : Post UInt32 :=
  fun result after events =>
    result = n ∧ after = h.push none ∧ events = ⟨.allocate n, true⟩ :: hist

def spec : Contract reserve Policy.unrestricted where
  pre := fun _ _ _ => True
  post := fun ρ h hist result after events =>
    let a := ρ .here
    let b := ρ (.there .here)
    let denied := (⟨.allocate a, false⟩ : Event) :: hist
    grantedSize a h hist result after events ∨
      grantedSize b h denied result after events ∨
      (result = 0 ∧ after = h ∧ events = ⟨.allocate b, false⟩ :: denied)
  correct := by
    intro ρ h hist _
    unfold reserve
    sys_wp
    simp (config := {contextual := true}) [Policy.unrestricted, grantedSize, Slice.store,
      Heap.store, Heap.lookup, Heap.dealloc, Slice.index, UInt32.lt_iff_toNat_lt,
      Bind.bind, Except.bind, Array.setIfInBounds, Array.set_push]

def main : IO Unit :=
  IO.println (CLI.pair (compile .p64 spec.certify))
