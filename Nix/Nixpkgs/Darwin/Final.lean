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

private def base (dir : StoreDir) (src : Sources) (files : Stage1.Files) :
    Define (BootRefs × Stage1.Tools) := do
  let boot ← initial src
  let tools ← Define.inScope "stage1" (Stage1.define {src, files, boot} dir)
  return (boot, tools)

/-- The same graph prefix is usable with just the initial source files. -/
public def stage1Graph (dir : StoreDir) (src : Sources) (files : Stage1.Files) :
    Except String Graph :=
  ((base dir src files).run {}).2.graph

/-- The native tools and later definitions extend the same name and fetch
tables on demand. All keys still participate in one dependency traversal. -/
public def finalGraph (dir : StoreDir) (src : Sources) (files : FinalFiles) : Except String Graph := do
  let ⟨f, fourth⟩ := files
  let ((b, tools), first) := (base dir src f.shared).run {}
  let definitions : Define Ref := do
    let native ← Define.inScope "stage1" (Native.define dir src f fourth.pkgWrapper b tools)
    let x ← Define.inScope "xclang" (Stage2.xclang dir src f b native)
    let second ← Define.inScope "stage2" (Stage2.define dir src f b native x)
    let third ← Define.inScope "stage3" (Stage3.define dir src f b native x second)
    Define.inScope "stage4" (Stage4.define dir src f.shared fourth b third)
  -- Allocate this once here. Inside a curried lookup Lean can move the
  -- allocation under the key argument and rebuild the index on every miss.
  let rest := Thunk.mk fun _ => (definitions.run first).2.graph
  return (← first.graph).fallback rest

/-- The final environment is the only root. Retrieve its shell from the
same schedule, so replacing Bash also changes the returned environment. -/
public def compileFinal (graph : Graph) : Except String (Plan (Except String StdEnv)) :=
  graph.project "stage4.stdenv" fun get => do
    return { system, shell := nix!"{← get "stage2.bash"}/bin/bash", stdenv := ← get "stage4.stdenv" }

public def finalPlan (dir : StoreDir) (src : Sources) (files : FinalFiles) :
    Except String (Plan (Except String StdEnv)) := do
  compileFinal (← finalGraph dir src files)

end Nixpkgs.Darwin
