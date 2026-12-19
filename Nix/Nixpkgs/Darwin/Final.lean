module

public import Nixpkgs.Darwin.Stage2
public import Nixpkgs.Darwin.Stage3
public import Nixpkgs.Darwin.Stage4

open Nix
namespace Nixpkgs.Darwin

/-- All local inputs after the first compiler bootstrap. -/
public structure FinalFiles where
  bootstrap : BootstrapFiles
  fourth : Stage4.Files

public def FinalFiles.collect {m : Type → Type} [Monad m] (add : String → m StorePath)
    (text : String → String → m StorePath) : m FinalFiles := do
  return ⟨← BootstrapFiles.collect add text, ← Stage4.Files.collect add⟩

/-- A single declaration pass from the seeds to the final environment.
Stage boundaries supply namespaces and typed references, never schedules. -/
public def finalGraph (dir : StoreDir) (src : Sources) (files : FinalFiles) : Except String Graph :=
  let ⟨f, fourth⟩ := files
  let definitions : Define Ref := do
    let b ← initial src
    let native ← Define.inScope "stage1" (Native.define dir src f fourth.pkgWrapper b)
    let x ← Define.inScope "xclang" (Stage2.xclang dir src f b native)
    let second ← Define.inScope "stage2" (Stage2.define dir src f b native x)
    let third ← Define.inScope "stage3" (Stage3.define dir src f b native x second)
    Define.inScope "stage4" (Stage4.define dir src f.shared fourth b third)
  (definitions.run {}).2.graph

/-- The final environment is the only root. Retrieve its shell from the
same schedule, so replacing Bash also changes the returned environment. -/
public def compileFinal (graph : Graph) : Except String (Plan (Except String StdEnv)) :=
  graph.project "stage4.stdenv" fun get => do
    return { system, shell := nix!"{← get "stage2.bash"}/bin/bash", stdenv := ← get "stage4.stdenv" }

public def finalPlan (dir : StoreDir) (src : Sources) (files : FinalFiles) :
    Except String (Plan (Except String StdEnv)) := do
  compileFinal (← finalGraph dir src files)

end Nixpkgs.Darwin
