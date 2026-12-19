module

public import Nixpkgs.Darwin.Stage2
public import Nixpkgs.Darwin.Stage3
public import Nixpkgs.Darwin.Stage4

open Nix
namespace Nixpkgs.Darwin

/-- Distinct stage graphs can request the same source. Share only identical
fixed-output recipes, as two fetchers of the same content may have different drvs. -/
private def shareFetches (jobs : Plan α) : Plan α :=
  let handle (job : Recipe) : StateT (List (Recipe × Output)) Plan Output := do
    if job.fixed.isNone then return ← liftM (derivation job)
    if let some (_, o) := (← get).find? (·.1 == job) then return o
    let o ← liftM (derivation job)
    modify ((job, o) :: ·)
    return o
  (jobs.run handle).run' []

/-- Local patches and hooks used after the first compiler bootstrap. -/
public structure FinalFiles where
  shared : Stage1.Files
  third : Stage3.Files
  fourth : Stage4.Files

public def FinalFiles.collect {m : Type → Type} [Monad m] (add : String → m StorePath) : m FinalFiles := do
  return ⟨← Stage1.Files.collect add, ← Stage3.Files.collect add, ← Stage4.Files.collect add⟩

/-- Assemble the pinned final Darwin environment with explicit prerequisites
for parts of the compiler and SDK bootstrap that have yet to be ported. -/
public def finalPlan (dir : StoreDir) (src : Sources) (files : FinalFiles)
    (inputs : Stage2.Inputs Output) :
    Except String (Plan (Except String StdEnv)) := do
  let ⟨shared, third, fourth⟩ := files
  let bootstrap ← plan src
  return shareFetches <| ExceptT.run do
    let b ← ExceptT.mk bootstrap
    let stage2 ← ofExcept (Stage2.plan dir src shared third fourth.pkgWrapper b inputs)
    let (p, inherited) ← ExceptT.mk stage2
    let stage3 ← ofExcept (Stage3.plan dir src shared third b p inherited)
    let prev ← ExceptT.mk stage3
    let stage4 ← ofExcept (Stage4.plan dir src shared fourth b prev)
    ExceptT.mk stage4

end Nixpkgs.Darwin
