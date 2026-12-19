module

public import Nixpkgs.Darwin.Stage1

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.PkgConfig
public section

structure Files where
  wrapper : StorePath
  setup : StorePath
  flags : StorePath
  utils : StorePath

def Files.collect {m : Type → Type} [Monad m] (add : String → m StorePath) : m Files := do
  let wrapper file := add ("build-support/pkg-config-wrapper/" ++ file)
  return {
    wrapper := ← wrapper "pkg-config-wrapper.sh"
    setup := ← wrapper "setup-hook.sh"
    flags := ← wrapper "add-flags.sh"
    utils := ← add "build-support/wrapper-common/utils.bash" }

def pkgVersion := "0.29.2"

def unwrapped (c : Context) (patches : List StorePath) (iconv : Output) : Plan Output := do
  let archive := Archive.tarball "https://pkg-config.freedesktop.org/releases" "pkg-config" pkgVersion "gz"
    ⟨.sha256, "b8acAWiMlFilfrmhZkyaujcszaQgoCv0Qp/mEOfn1ZE=", by decide⟩
  let src ← c.fetchEnv.fetch archive.name archive.urls archive.hash (legacyHash := true)
  let patch := "substituteInPlace ./config.guess ./glib/config.guess --replace-fail /usr/bin/uname uname\nrm -f check/check-requires-private check/check-gtk check/missing\n"
  c.build "pkg-config" pkgVersion src [
    ("patches", sourcePaths patches), ("postPatch", .str patch),
    ("buildInputs", inputs [iconv]), ("configureFlags", strings ["--with-internal-glib"]),
    ("doCheck", flag true), ("postInstall", .str "rm -f \"$out\"/bin/*-pkg-config")]
    ["out", "man", "doc"] (mainProgram "pkg-config" ++ [("NIX_CFLAGS_COMPILE", .str "-Wno-int-conversion")])

/-- replaceVarsWith for the wrapper's shell-safe substitutions, in attribute order. -/
def replace (e : BuildEnv) (name : String) (src : StorePath) (vars : Env)
    (executable := false) : Plan Output :=
  let args := join " " (vars.map fun kv => nix!"--replace-fail @{kv.1}@ {kv.2}")
  let build := phase (include_str "phases/replace-vars.sh") [("substitutions", args)]
  let fields : Attrs := if executable then [("dir", .str "bin"), ("isExecutable", flag true)] else []
  e.structured name (fields ++ [
    ("src", .str src), ("doCheck", flag true), ("dontUnpack", flag true),
    ("preferLocalBuild", flag true), ("allowSubstitutes", flag false),
    ("buildPhase", .str build), ("checkPhase", .str (include_str "phases/check-vars.sh"))])
    (if executable then mainProgram name else [])

def wrap (e : BuildEnv) (files : Files) (pkg expand : Output) (lite := false) : Plan Output := do
  let program := if lite then "pkgconf" else "pkg-config"
  let name := if lite then "pkgconf-lite-wrapper" else "pkg-config-wrapper"
  let version := if lite then "3.0.10" else pkgVersion
  let docs := if lite then [] else ["man", "doc"]
  let salt : BuildString := "arm64_apple_darwin"
  let wrapper : BuildString := "PKG_CONFIG_WRAPPER"
  let role ← e.setupHook "pkg-config-role-hook" e.src.role
    [("name", "pkg-config-role-hook"), ("suffixSalt", salt), ("wrapperName", wrapper)]
  let setup ← e.setupHook "pkgs-config-setup-hook" files.setup
    [("baseBinName", program), ("targetPrefix", "")]
  let flags ← replace e "add-flags.sh" files.flags [("suffixSalt", salt)]
  let utils ← replace e "utils.bash" files.utils [
    ("darwinMinVersion", "14.0"), ("expandResponseParams", nix!"{expand}/bin/expand-response-params"),
    ("suffixSalt", salt), ("wrapperName", wrapper)]
  let install := phase (include_str "phases/install-pkg-config.sh")
    [("bash", shell e.tools), ("pkg", pkg), ("wrapper", files.wrapper), ("program", program)]
  let links := join "" (docs.map fun o => nix!"ln -s {pkg.ref o} ${o}\n")
  let fixup := nix!"printWords {pkg} > $out/nix-support/propagated-user-env-packages\n{links}install -m444 -T {flags} $out/nix-support/add-flags.sh\ninstall -m444 -T {utils} $out/nix-support/utils.bash\n"
  e.structured s!"{name}-{version}" (package name version ++ [
    ("preferLocalBuild", flag true), ("dontBuild", flag true), ("dontConfigure", flag true),
    ("dontUnpack", flag true), ("installPhase", .str install), ("postFixup", .str fixup),
    ("setupHooks", .array [.str (nix!"{role}/nix-support/setup-hook"),
      .str (nix!"{setup}/nix-support/setup-hook")])])
    (mainProgram program) (parallel := true) (outputs := "out" :: docs)

end
end Nixpkgs.Darwin.PkgConfig
