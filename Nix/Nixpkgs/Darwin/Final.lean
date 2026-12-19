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

/-- All local inputs after the first compiler bootstrap. -/
public structure FinalFiles where
  bootstrap : BootstrapFiles
  fourth : Stage4.Files

public def FinalFiles.collect {m : Type → Type} [Monad m] (add : String → m StorePath)
    (text : String → String → m StorePath) : m FinalFiles := do
  return ⟨← BootstrapFiles.collect add text, ← Stage4.Files.collect add⟩

/-- From the bootstrap seeds to the final Darwin environment. Only source
files and the logical store directory are inputs to the compiler. -/
public def finalPlan (dir : StoreDir) (src : Sources) (files : FinalFiles) :
    Except String (Plan (Except String StdEnv)) := do
  let ⟨f, fourth⟩ := files
  let bootstrap ← plan src
  return shareFetches <| ExceptT.run do
    let b ← ExceptT.mk bootstrap
    let native ← ExceptT.mk (← ofExcept (Native.plan dir src f fourth.pkgWrapper b))
    let x ← liftM (Stage2.xclang dir src f b native)
    let second ← liftM (Stage2.plan dir src f b native x)
    let third ← ExceptT.mk (Stage3.plan dir src f b native x second)
    ExceptT.mk (← ofExcept (Stage4.plan dir src f.shared fourth b third))

end Nixpkgs.Darwin
