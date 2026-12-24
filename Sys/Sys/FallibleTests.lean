module
import Sys.Examples
import Sys.VCGen
import Sys.Audit
import Sys.Optimize

open MetaCompilation.Runtime
namespace Sys.FallibleTests

open scoped Sys.Allocation

def releaseProbe := sys% (n : UInt32) do
  match tryAlloc n with
  | none => return false
  | some buf =>
    release buf
    return true

example : Contract releaseProbe Policy.unrestricted where
  pre := fun _ _ _ => True
  post := fun ρ h hist accepted after events =>
    after = (if accepted then h.push none else h) ∧ events = ⟨.allocate (ρ .here), accepted⟩ :: hist
  correct := by
    intro ρ h hist _
    unfold releaseProbe
    sys_vcgen
    all_goals grind

def retry := sys% (n : UInt32) do
  let mut answer := 0
  for i in [:2] do
    match tryAlloc n with
    | none => answer := answer + 1
    | some buf =>
      release buf
      answer := answer + 10
  return answer

def afterDenial : Policy.unrestricted.Handler := fun hist q =>
  match q with
  | .allocate _ => ⟨!hist.isEmpty, trivial⟩
  | .foreign .. => ⟨0, trivial⟩
  | .call _ _ h => ⟨.ok (0, h), trivial⟩

example : retry.eval afterDenial (Env.push Env.empty 7) #[] [] =
    ([⟨.allocate 7, true⟩, ⟨.allocate 7, false⟩], .ok (11, #[none])) := rfl

example : (retry.optimize .empty).eval afterDenial (Env.push Env.empty 7) #[] [] =
    ([⟨.allocate 7, true⟩, ⟨.allocate 7, false⟩], .ok (11, #[none])) := rfl

def stale := sys% (n : UInt32) do
  match tryAlloc n with
  | none => return 0
  | some buf =>
    release buf
    get buf 0

example : stale.eval Policy.reliable.fallback (Env.push Env.empty 1) #[] [] =
    ([⟨.allocate 1, true⟩], .error .invalidRef) := rfl

example : stale.eval afterDenial (Env.push Env.empty 1) #[] [] =
    ([⟨.allocate 1, false⟩], .ok (0, #[])) := rfl

-- A proof under a guaranteed-success policy cannot justify ignoring null.
example : ¬ Examples.probe.Supported Policy.reliable .p64 := by
  intro ok
  have bad := ok.1.2 [] 0 false (by simp)
  contradiction

/-- error: unknown sys variable -/
#guard_msgs in
#check sys% () do
  match tryAlloc 1 with
  | none => release buf
  | some buf => release buf

/-- error: expected none and some for tryAlloc -/
#guard_msgs in
#check sys% () do
  match tryAlloc 1 with
  | some buf => release buf

end Sys.FallibleTests
