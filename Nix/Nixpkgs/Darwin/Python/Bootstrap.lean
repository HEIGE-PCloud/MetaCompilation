module

public import Nixpkgs.Darwin.Python.Interpreter

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Python
public section

/-- The bootstrap wheels and the final Python modules share their sources. -/
structure Module where
  name : String
  version : String
  src : Output

structure Sources where
  flit : Module
  installer : Module
  packaging : Module
  hooks : Module
  tomli : Module
  build : Module

private def pypi (fetch : BuildEnv) (name version : String) (hash : Hash) : Plan Module := do
  let pname := name.replace "-" "_"
  let file := s!"{pname}-{version}.tar.gz"
  let src ← fetch.fetch file [s!"mirror://pypi/{pname.take 1}/{pname}/{file}"] hash
  return ⟨name, version, src⟩

def sources (fetch : BuildEnv) : Plan Sources := do
  let flit := "3.12.0"
  let installer := "1.0.1"
  let tomli := "2.4.1"
  let build := "1.5.1"
  return {
    flit := ⟨"flit-core", flit, ← fetch.github "pypa" "flit" flit
      ⟨.sha256, "oWV+KK22+iK99iCOCKCV1OCLq2Ef1bcYRKXT5GHwiL8=", by decide⟩⟩
    installer := ⟨"installer", installer, ← fetch.github "pypa" "installer" installer
      ⟨.sha256, "GkHLZfzHfTcBL8wQmIGlNkVodEw9Pih4i1SS36mSfBo=", by decide⟩⟩
    packaging := ← pypi fetch "packaging" "26.3"
      ⟨.sha256, "lO3CVkJK84di6zEwbu0ovrnw78UKiDdJLJ1v1gBK7Xk=", by decide⟩
    hooks := ← pypi fetch "pyproject-hooks" "1.2.0"
      ⟨.sha256, "HoWb1cQPrpRIZC3Yca30WeXiCEGG6NLCp5qCTJcNofg=", by decide⟩
    tomli := ⟨"tomli", tomli, ← fetch.github "hukkin" "tomli" tomli
      ⟨.sha256, "MBcmp0SeK/wum3c2c/eu8VEofXDguolHI30QwKahAGE=", by decide⟩⟩
    build := ⟨"build", build, ← fetch.github "pypa" "build" build
      ⟨.sha256, "vm47wuSEKfU4CjonokylTyGe62jGS/5m2dhLKhY5TPc=", by decide⟩ (tag := true)⟩ }

structure Wheels where
  installer : Output
  packaging : Output
  build : Output

/-- Bootstrap flit-core and installer directly. Then build the PEP 517
frontend with its dependencies kept private to the wrapper. -/
def bootstrap (c : Context) (files : Files) (s : Sources) (python wrapper : Output) : Plan Wheels := do
  let py := interpreter python
  let module (m : Module) (build install : BuildString) (extra : Attrs := []) (env : Attrs := []) :=
    c.build s!"{executable}-bootstrap-{m.name}" m.version m.src (extra ++ [
      ("buildPhase", .str (nix!"runHook preBuild\n\n{build}\n\nrunHook postBuild\n")),
      ("installPhase", .str (nix!"runHook preInstall\n\n{install}\n\nrunHook postInstall\n"))])
      (env := env) (parallel := false)
  let build := nix!"{py} -m flit_core.wheel"
  let flit ← module s.flit build
    (nix!"{py} bootstrap_install.py dist/flit_core-*.whl \\\n  --install-root \"$out\" --installdir \"/{site}\"")
    [("postPatch", .str "cd flit_core")]
  let build := nix!"PYTHONPATH=\"{flit}/{site}\" \\\n  {build}"
  let installer ← module s.installer build
    (nix!"PYTHONPATH=src {py} -m installer \\\n  --destdir \"$out\" --prefix \"\" dist/installer-*.whl")
    [("patches", sourcePaths [files.cross])]
  let install := nix!"PYTHONPATH=\"{installer}/{site}\" \\\n  {py} -m installer \\\n    --destdir \"$out\" --prefix \"\" dist/*.whl"
  -- The runtime dependency checker needs a packaging wheel without makeWrapper.
  let packaging ← module s.packaging build install
  let deps : Attrs := [("nativeBuildInputs", inputs [wrapper])]
  let wrapped ← module s.packaging build install deps
  let hooks ← module s.hooks build install deps
  let tomli ← module s.tomli build install deps
  let wrap := join " \\\n  " (("wrapProgram $out/bin/pyproject-build" : BuildString) ::
    ([("$out" : BuildString), hooks, wrapped, tomli].map fun lib => nix!"--prefix PYTHONPATH : \"{lib}/{site}\""))
  let frontend ← module s.build build (nix!"{install}\n\n{wrap}") deps (mainProgram "pyproject-build")
  return {installer, packaging, build := frontend}

end
end Nixpkgs.Darwin.Python
