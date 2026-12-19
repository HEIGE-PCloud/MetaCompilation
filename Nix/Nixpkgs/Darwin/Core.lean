module

public import Nixpkgs.Darwin.Core.Recipe

open Nix
namespace Nixpkgs.Darwin.Core

public def targets : List String := ["stdenv", "git", "python3", "nix", "go", "cargo"]

private abbrev Bindings := Std.HashMap String Output

-- The handwritten plans also produce intermediate archives and hooks.
-- Bind them in the next stage, without submitting duplicate recipes.
-- The only repeated name within a stage is Perl. Its full variant depends
-- on the minimal one, so the final binding is always the full variant.
private def capture (stage : String) (seen : Bindings) (p : Plan α) : Plan (α × Bindings) :=
  match p with
  | .done a => pure (a, seen)
  | .step job next => .step job fun out =>
    capture stage (seen.insert (stage ++ job.name) out) (next out)

private def extend (graph : Graph) (seen : Bindings) : Graph := fun name =>
  match seen[name]? with
  | some out => some (.imported out)
  | none => graph name

/-- Bootstrap the final Darwin stdenv. Consumers of the resulting package
set reuse all previously selected producers, including intermediate tools. -/
public def Catalog.packages (catalog : Catalog) (src : Sources) (files : Stage1.Files)
    : Except String (Plan (Except String PackageSet)) := do
  let dir := catalog.dir
  let initial ← Darwin.plan src
  let assemble : ExceptT String Plan PackageSet := do
    let (result, boot) ← liftM (capture "boot/" {} initial)
    let b ← ofExcept result
    let stage1 := Stage1.packages dir src files b
    let early ← ofExcept (stage1.select (Stage1.targets.map Target.mk)).plan
    let (_, seen) ← liftM (capture "stage1/" boot early)
    let graph := extend catalog.recipes seen
    let program ← ofExcept ((graph.schedule ["stdenv", catalog.shellName]).mapError toString)
    let values ← liftM (program.schedule.emit pure)
    let [stdenv, bash] := program.targets.map values.get
      | throw "unexpected stdenv selection"
    let bindings := program.schedule.foldOutputs values seen Std.HashMap.insert
    return .ofGraph dir { system, shell := shell bash, stdenv } (extend catalog.recipes bindings)
  return assemble.run

end Nixpkgs.Darwin.Core
