module

public import Nixpkgs.Darwin.Python.Interpreter

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Python
public section

/-- wrap-python.nix skips strings, comments and imports before inserting its preamble. -/
private def magicalSedExpression : String :=
  let skip (i : Nat) (q : String) :=
    let stop := if i > 2 then "[^\\\\]" ++ q else q
    let label := "q" ++ toString i
    "/^[a-z]?" ++ q ++ "/ {\n  /" ++ q ++ q ++ "|" ++ q ++ ".*" ++ stop ++ "/{n;br}\n  :" ++
      label ++ "; n; /^" ++ q ++ "/{n;br}; /" ++ stop ++ "/{n;br}; b" ++ label ++ "\n}\n"
  let preamble := (include_str "wrap-preamble.sh").replace "\n" ";"
  "1 {\n  :r\n  /\\\\$|,$/{N;br}\n  /__future__|^ |^ *(#.*)?$/{n;br}\n  " ++
    skip 1 "'\"'''\"'" ++ skip 2 "\"\"\"" ++ skip 3 "\"" ++ skip 4 "'\"'\"'" ++
    "\n  /^[^# ]/i " ++ preamble ++ "\n}\n"

private def ensureNewer (e : BuildEnv) (findutils : Output) : Plan Output := do
  let text := phase (include_str "ensure-newer.sh") [("findutils", findutils)]
  let script ← e.structured "ensure-newer-sources-hook.sh" [
    ("buildCommand", .str (include_str "write-text.sh")),
    ("executable", flag true), ("destination", .str ""), ("checkPhase", .str ""),
    ("text", .str text), ("allowSubstitutes", flag false), ("preferLocalBuild", flag true)]
  let command := nix!"mkdir -p $out/nix-support\ncp {script} $out/nix-support/setup-hook\nrecordPropagatedDependencies\n"
  let name := "ensure-newer-sources-hook"
  e.structured name (package name envVersion ++ [
    ("buildCommand", .str command), ("passAsFile", strings ["buildCommand"])]) (parallel := true)

structure Hooks where
  wrap : Output
  newer : Output
  removeTests : Output
  removeBytecode : Output
  imports : Output
  namespaces : Output
  outputDist : Output
  conflicts : Output

def hooks (e : BuildEnv) (files : Files) (p : Inputs) (python : Output) : Plan Hooks := do
  let exe := interpreter python
  let wrap ← e.setupHook "wrap-python-hook" files.wrap [
    ("executable", exe), ("magicalSedExpression", magicalSedExpression),
    ("python", python), ("pythonHost", python), ("sitePackages", site)] [p.makeWrapper]
  let newer ← ensureNewer e p.findutils
  let removeTests ← e.setupHook "python-remove-tests-dir-hook" files.removeTests [("pythonSitePackages", site)]
  let removeBytecode ← e.setupHook "python-remove-bin-bytecode-hook" files.removeBytecode
  let imports ← e.setupHook "python-imports-check-hook.sh" files.checkImports
    [("pythonCheckInterpreter", exe), ("pythonSitePackages", site)]
  let namespaces ← e.setupHook "python-namespaces-hook.sh" files.namespaces
    [("findutils", p.findutils), ("pythonSitePackages", site)]
  let outputDist ← e.setupHook "python-output-dist-hook" files.outputDist
  let conflicts ← e.setupHook "python-catch-conflicts-hook" files.catchConflicts [
    ("catchConflicts", files.conflictScript), ("pythonInterpreter", exe), ("pythonSitePackages", site)]
  return {wrap, newer, removeTests, removeBytecode, imports, namespaces, outputDist, conflicts}

def runtimeHook (e : BuildEnv) (files : Files) (python packaging : Output) :=
  e.setupHook "python-runtime-deps-check-hook.sh" files.checkRuntime [
    ("hook", files.runtimeScript), ("pythonInterpreter", interpreter python), ("pythonSitePackages", site)]
    [packaging]

def installHook (e : BuildEnv) (files : Files) (python installer : Output) :=
  e.setupHook "pypa-install-hook" files.pypaInstall [
    ("python", interpreter python), ("pythonInterpreter", interpreter python),
    ("pythonSitePackages", site)] [installer]

def buildHook (e : BuildEnv) (files : Files) (build : Output) (wheel : Option Output) : Plan Output := do
  -- The bootstrap override sets wheel to null, retaining its list position.
  let propagated := wheel.map (fun w => Attr.str w) |>.getD (.literal .null)
  e.setupHook "pypa-build-hook.sh" files.pypaBuild [("build", build)]
    (propagatedAttrs := .array [propagated])

def metadataHook (e : BuildEnv) (files : Files) (python withPackaging : Output) :=
  e.setupHook "python-metadata-check-hook.sh" files.checkMetadata [
    ("compareMetadata", files.compareScript), ("pythonInterpreter", interpreter python),
    ("pythonSitePackages", site), ("pythonWithPackaging", interpreter withPackaging),
    ("retrieveMetadata", files.retrieveScript)]

/-- The interpreter and its chosen packages are linked into an environment.
Each package gets its default output and the explicitly requested out output. -/
def withPackages (e : BuildEnv) (p : Inputs) (builder bin python : Output) (extra : List Output) : Plan Output :=
  let selected := python :: extra ++ [bin]
  let chosen := selected.map fun o => Attr.obj [("paths", paths [o, o]), ("priority", .literal (.num 5))]
  let post := phase (include_str "wrap-env.sh") [
    ("paths", join " " (selected.map (fun (o : Output) => (o : BuildString)))),
    ("python.executable", executable), ("python.interpreter", interpreter python), ("args", ""),
    ("pythonExecutable", nix!"{outPlaceholder}/bin/{executable}"),
    ("pythonPath", nix!"{outPlaceholder}/{site}")]
  e.structured s!"python3-{version}-env" [
    ("nativeBuildInputs", inputs [p.makeBinaryWrapper]),
    ("buildCommand", .str (nix!"{p.perl}/bin/perl -w {builder}\neval \"$postBuild\"\n")),
    ("chosenOutputs", .array chosen), ("postBuild", .str post), ("extraOutputsToInstall", strings ["out"]),
    ("pathsToLink", strings ["/"]), ("allowSubstitutes", flag false), ("preferLocalBuild", flag true),
    ("manifest", .str ""), ("extraPathsFrom", .str ""), ("extraPrefix", .str ""),
    ("ignoreCollisions", flag false), ("ignoreSingleFileOutputs", flag false),
    ("includeClosures", flag false), ("checkCollisionContents", flag true)] (mainProgram executable)

end
end Nixpkgs.Darwin.Python
