module

public import Nixpkgs.Darwin.Python.Bootstrap
public import Nixpkgs.Darwin.Python.Hooks

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Python

public structure Results where
  python : Ref
  ninja : Ref
  meson : Ref
  psutilEnv : Ref

/-- Tools available to a particular generation of buildPythonPackage. -/
private structure Tooling where
  c : Context
  python : Ref
  common : Hooks
  build : Ref
  check : Ref
  install : Ref
  metadata : Option Ref := none

/-- Native pyproject branch of mk-python-derivation.nix. A Python application
keeps its unprefixed name and skips the metadata check. -/
private def Tooling.pyproject (t : Tooling) (m : Module) (native : List Ref)
    (fields : Attrs := []) (env : Attrs := []) (deps : List Ref := [])
    (imports : List String := []) (conflicts := false) (relax : Option Ref := none)
    (application := false) (fixup : TemplateString := "") : Define Ref :=
  let h := t.common
  let tools := [t.python, h.wrap, h.newer, h.removeTests] ++
    (if conflicts then [h.conflicts] else []) ++ relax.toList ++
    [h.removeBytecode, t.build, t.check, t.install, h.imports] ++
    (if application then [] else t.metadata.toList) ++ [h.namespaces, h.outputDist] ++ native
  let name := (if application then "" else executable ++ "-") ++ m.name ++ "-" ++ m.version
  let checks := if imports.isEmpty then [] else [("pythonImportsCheck", strings imports)]
  let outputs := ["out", "dist"]
  let checksByOutput := TemplateAttr.obj (outputs.map fun o => (o, .obj [("disallowedReferences", .array [])]))
  t.c.env.structured name (package m.name m.version ++ [
    ("src", .str m.src), ("outputChecks", checksByOutput), ("nativeBuildInputs", inputs tools),
    ("propagatedBuildInputs", inputs (deps ++ [t.python])),
    ("catchConflicts", flag true), ("dontWrapPythonPrograms", flag false),
    ("postFixup", .str (pkg!"wrapPythonPrograms\n{fixup}"))] ++ fields ++ checks)
    (("LANG", .str "en_US.UTF-8") :: env) (outputs := outputs)

private def ninja (c : Context) (files : Files) (python shellFiles : Ref) : Define Ref := do
  let release := "1.13.2"
  let src ← c.fetchEnv.github "ninja-build" "ninja" ("v" ++ release)
    ⟨.sha256, "D9HsIjv8EJ1qAdXFAKy260K77cCvopgQ2Fx6uXpt6VI=", by decide⟩ (tag := true)
  c.build "ninja" release src [
    ("depsBuildBuild", inputs [c.host.cc]),
    ("nativeBuildInputs", .array [.str python, .literal .null, .str shellFiles]),
    ("patches", sourcePaths [files.ninjaPatch]), ("setupHook", .str files.ninjaHook),
    ("postPatch", .str (include_str "Python/ninja-post-patch.sh")),
    ("buildPhase", .str (include_str "Python/ninja-build.sh")),
    ("installPhase", .str (include_str "Python/ninja-install.sh"))]
    (env := mainProgram "ninja") (parallel := false)

private def setuptools (t : Tooling) (files : Files) : Define Ref := do
  let release := "83.0.0"
  let src ← t.c.fetchEnv.github "pypa" "setuptools" ("v" ++ release)
    ⟨.sha256, "Gn2gH2LnsgeX1MvDRBbnFnI6WjkjBFItU4SelowkjBc=", by decide⟩ (tag := true)
  let postPatch := pkg!"sed -i \"/coherent.licensed/d\" pyproject.toml\n\n# Substitute version for reproducible builds\nsubstituteInPlace setuptools/version.py \\\n  --replace-fail '@version@' '{release}'\n"
  t.pyproject ⟨"setuptools", release, src⟩ [] [
    ("patches", sourcePaths [files.setuptoolsPatch]), ("postPatch", .str postPatch),
    ("preBuild", .str "export SETUPTOOLS_INSTALL_WINDOWS_SPECIFIC_FILES=0\n")]

private def psutil (t : Tooling) (setup : Ref) : Define Ref := do
  let release := "7.2.2"
  let src ← t.c.fetchEnv.github "giampaolo" "psutil" ("release-" ++ release)
    ⟨.sha256, "plBv24QgNzmVMV2lFxCbNwHKtd620thJayWdjs4estw=", by decide⟩ (tag := true)
  t.pyproject ⟨"psutil", release, src⟩ [setup] [
    ("postPatch", .str "substituteInPlace psutil/arch/osx/cpu.c \\\n  --replace-fail kIOMainPortDefault kIOMasterPortDefault\n"),
    ("enabledTestPaths", strings ["tests/test_system.py"]),
    ("disabledTests", strings ["cpu_freq", "cpu_times", "disk_io_counters", "sensors_battery",
      "sensors_temperatures", "user", "test_disk_partitions", "test_heap_info"]),
    ("preCheck", .str "rm -rf psutil\n")] (imports := ["psutil"]) (conflicts := true)

private def meson (dir : TemplateString) (t : Tooling) (e : BuildEnv) (files : Files) (p : Inputs)
    (setup : Ref) : Define Ref := do
  let release := "1.12.1"
  let src ← t.c.fetchEnv.github "mesonbuild" "meson" release
    ⟨.sha256, "cQphgkEWNpjjs7DuV5+6KGDhsmQ4x09cH+FU0lfoB0Y=", by decide⟩ (tag := true)
  let rpath ← PkgConfig.replace e "001-fix-rpath.patch" files.rpathPatch [("storeDir", dir)]
  let patches := [.str files.cmakePatch, .str rpath] ++ files.mesonPatches.map (fun (f : SourceRef) => TemplateAttr.str f)
  let skipped := ["common/66 vcstag", "linuxlike/6 subdir include order",
    "linuxlike/9 compiler checks with dependencies", "linuxlike/14 static dynamic linkage",
    "osx/7 bitcode", "common/282 -D_FORTIFY_SOURCE=2 and -O0", "common/184 openmp"]
  let check := phase (include_str "Python/meson-check.sh") [("core", p.coreutils)]
  let remove := String.intercalate "\n" (skipped.map fun f => s!"rm -vr \"test cases/{f}\";")
  let test := pkg!"runHook preCheck\n{check}\n{remove}\npython ./run_project_tests.py\nrunHook postCheck"
  let fixup := phase (include_str "Python/meson-fixup.sh") [("python", interpreter t.python)]
  t.pyproject ⟨"meson", release, src⟩ [p.installShellFiles, setup] [
    ("patches", .array patches), ("setupHook", .str files.mesonHook),
    ("postInstall", .str (include_str "Python/meson-install.sh")), ("installCheckPhase", .str test)]
    (mainProgram "meson" ++ [("hostPlatform", .str system)])
    (conflicts := true) (application := true) (fixup := fixup)

/-- Rebuild the frontends in dependency order. Switch to the final installer
as soon as it is available. Metadata checks require packaging in a wrapper. -/
public def define (dir : TemplateString) (c : Context) (noCC : BuildEnv) (files : Files)
    (p : Inputs) : Define Results := do
  let python ← Define.named "python" (cpython dir c noCC files p)
  let ninja ← ninja c files python p.installShellFiles
  let s ← sources c.fetchEnv
  let first ← bootstrap c files s python p.makeWrapper
  let common ← hooks noCC files p python
  let initial : Tooling := {
    c, python, common, build := ← Define.inScope "bootstrap" (buildHook noCC files first.build none)
    check := ← Define.inScope "bootstrap" (runtimeHook noCC files python first.packaging)
    install := ← Define.inScope "bootstrap" (installHook noCC files python first.installer) }
  let flit ← initial.pyproject s.flit [] [("postPatch", .str "cd flit_core")]
  let installer ← initial.pyproject s.installer [flit] [("patches", sourcePaths [files.cross])]
  let mid := {initial with install := ← installHook noCC files python installer}
  let packaging ← mid.pyproject s.packaging [flit] (imports := ["packaging", "packaging.metadata",
    "packaging.requirements", "packaging.specifiers", "packaging.tags", "packaging.version"])
  let projectHooks ← mid.pyproject s.hooks [flit] (imports := ["pyproject_hooks"])
  let release := "0.47.0"
  let wheelSrc ← c.fetchEnv.github "pypa" "wheel" release
    ⟨.sha256, "/5OxFySesdsFsuUbhdhcgFPsry8RSy5ZshG0TWGncVY=", by decide⟩ (tag := true)
  let wheel : Ref ← mid.pyproject ⟨"wheel", release, wheelSrc⟩ [flit]
    (env := mainProgram "wheel") (imports := ["wheel"])
  let relax ← noCC.setupHook "python-relax-deps-hook" files.relax [
    ("pythonInterpreter", interpreter python), ("pythonSitePackages", site), ("wheel", wheel)]
  let build ← mid.pyproject s.build [flit] [("pythonRemoveDeps", strings ["importlib-metadata"])]
    (mainProgram "pyproject-build") [packaging, projectHooks] ["build"] (relax := some relax)
  let builder ← PkgConfig.replace noCC "builder.pl" files.builder [("storeDir", dir)]
  let bin ← runCommand noCC s!"python3-{version}-env-bin" "mkdir -p $out/bin\n"
  let env := withPackages noCC p builder bin python
  let metadata ← metadataHook noCC files python (← env [packaging])
  let final := {mid with
    build := ← buildHook noCC files build (some wheel)
    check := ← runtimeHook noCC files python packaging
    metadata := some metadata }
  let setup ← setuptools final files
  let psutilEnv ← Define.named "psutilEnv" (env [← psutil final setup])
  let meson ← meson dir final noCC files p setup
  return {python, ninja, meson, psutilEnv}

end Nixpkgs.Darwin.Python
