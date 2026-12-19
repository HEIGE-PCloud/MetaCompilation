module

public import Nixpkgs.Darwin.Sources
public import Nixpkgs.Package

open Nix
namespace Nixpkgs.Darwin

public section

abbrev Env := List (String × BuildString)
abbrev Attrs := List (String × Attr)

def system := "aarch64-darwin"
def llvmVersion := "21.1.8"
def envVersion := "26.05pre-git"

private def hostDeps := ["/bin/sh", "/usr/lib/libSystem.B.dylib", "/usr/lib/system/libunc.dylib"]
private def buildDeps := hostDeps ++ ["/dev/zero", "/dev/random", "/dev/urandom", "/bin/sh"]

def join (sep : BuildString) : List BuildString → BuildString
  | [] => ""
  | [x] => x
  | x :: y :: ys => x ++ sep ++ join sep (y :: ys)

/-- Splice store references into literal shell fragments, retaining their contexts. -/
def phase (text : String) (vars : Env) : BuildString :=
  vars.foldl (fun acc (key, value) => ⟨acc.parts.flatMap fun
    | .text s => (join value ((s.splitOn ("@" ++ key ++ "@")).map (fun (x : String) => (x : BuildString)))).parts
    | ref => [ref]⟩) (text : BuildString)

private def plain (name platform : String) (builder : BuildString) (args : List BuildString)
    (env : Env) : Recipe :=
  { name, system := platform, builder, args
    env := [("name", (name : BuildString)), ("system", (platform : BuildString)), ("builder", builder)] ++ env }

def seed (name : String) (hash : Hash) (unpack : Bool) : Plan Output :=
  let base := "http://tarballs.nixos.org/stdenv/aarch64-apple-darwin/d8657587c0c1ce2191b4b489299c386b5b7148c6/"
  let url := base ++ (if unpack then "unpack.nar.xz" else name)
  let job := plain name "builtin" "builtin:fetchurl" [] [
    ("url", url), ("urls", url), ("preferLocalBuild", "1"), ("executable", ""),
    ("impureEnvVars", "http_proxy https_proxy ftp_proxy all_proxy no_proxy"),
    ("unpack", if unpack then "1" else ""), ("outputHash", hash.sri), ("outputHashAlgo", ""),
    ("outputHashMode", if unpack then "recursive" else "flat")]
  derivation { job with fixed := some (if unpack then .nar else .flat, hash) }

def bootstrapTools (unpack archive : Output) : Plan Output :=
  -- Nix's placeholder for the output named "out", independent of the store directory.
  let placeholder : BuildString := "/1rz4g4znpzjwh1xymhjpm42vipw92pr73vdgl6xs1hycac8kf2n9"
  derivation <| plain "bootstrap-tools" system (nix!"{unpack}/bin/bash")
    [nix!"{unpack}/bootstrap-tools-unpack.sh", archive]
    [("PATH", nix!"{placeholder}/bin:{unpack}/bin"), ("__impureHostDeps", String.intercalate " " hostDeps)]

def shell (tools : Output) : BuildString := nix!"{tools}/bin/bash"

/-- Only the next environment adds the wrapped compiler, SDK and GNU config. -/
structure Toolchain where
  cc : Output
  sdk : Output
  locale : Output
  updateConfig : Output
  config : Output

/-- The last step of stdenv/generic/default.nix, shared across Darwin stages. -/
def mkEnvironment (src : Sources) (name : String) (bash : Output)
    (initial native build : List BuildString) (locale : Option Output)
    (bootstrapShell : Bool) (allowed : Option (List BuildString) := none)
    (disallowed : List BuildString := []) (stageHook := true) : Plan Output :=
  let bootstrap : BuildString := if bootstrapShell then
    "# Don't patch #!/interpreter because it leads to retained\n# dependencies on the bootstrapTools in the final stdenv.\ndontPatchShebangs=1\n"
    else ""
  let common : BuildString := r##"export NIX_ENFORCE_NO_NATIVE=${NIX_ENFORCE_NO_NATIVE-1}
export NIX_ENFORCE_PURITY=${NIX_ENFORCE_PURITY-1}
export NIX_IGNORE_LD_THROUGH_GCC=1

stripDebugFlags="-S" # llvm-strip does not support "-p" for Mach-O
"##
  -- The intermediate stage function also appends its empty extra pre-hook.
  let extra : BuildString := if stageHook then "\n" else ""
  let localeHook : BuildString := match locale with
    | none => ""
    | some o => nix!"export PATH_LOCALE={o}/share/locale\n"
  let tail : BuildString := "export NIX_DONT_SET_RPATH_FOR_BUILD=1\nexport NIX_DONT_SET_RPATH=1\nexport NIX_NO_SELF_RPATH=1\nexport MACOSX_DEPLOYMENT_TARGET=14.0\n"
  let limits : Env := allowed.toList.map fun paths =>
    ("allowedRequisites", join " " (paths ++ native ++ build))
  derivation <| plain name system (shell bash) ["-e", src.builder] (limits ++ ([
    ("__impureHostDeps", String.intercalate " " hostDeps), ("__sandboxProfile", ""),
    ("pname", name), ("version", envVersion), ("disallowedRequisites", join " " disallowed),
    ("setup", src.setup), ("shell", shell bash), ("initialPath", join " " initial),
    ("preHook", bootstrap ++ common ++ extra ++ localeHook ++ tail),
    ("defaultBuildInputs", join " " build), ("defaultNativeBuildInputs", join " " native)] : Env))

def nativeHooks (src : Sources) : List BuildString :=
  src.hooks.map (fun (p : StorePath) => (p : BuildString))

def environment (src : Sources) (tools : Output) (name : String)
    (next : Option Toolchain := none) (noCC := false) : Plan Output :=
  let hooks := nativeHooks src
  let (native, inputs, locale) : List BuildString × List BuildString × Option Output := match next with
    | none => (hooks, [], none)
    | some t => ([(t.updateConfig : BuildString), t.config] ++ hooks ++
        (if noCC then [] else [(t.cc : BuildString)]), (if noCC then [] else [t.sdk]), some t.locale)
  mkEnvironment src name tools [tools, "", tools] native inputs locale true

/-- At each transition the previous shell, file and locale initialize the
builder. The no-CC variant omits both the compiler and the SDK. -/
structure Transition where
  shell : Output
  file : Output
  locale : Output
  update : Output
  config : Output

def Transition.make (t : Transition) (src : Sources) (seed : Output) (stage : String)
    (compiler : Option (Output × Output)) (bootstrapShell : Bool) (builder := t.shell) : Plan Output :=
  let native : List BuildString := [t.update, t.config]
  let name := "bootstrap-" ++ stage ++ "-stdenv-darwin" ++ if compiler.isNone then "-no-cc" else ""
  let cc := compiler.toList.map fun pair => (pair.1 : BuildString)
  let sdk := compiler.toList.map fun pair => (pair.2 : BuildString)
  mkEnvironment src name builder [t.shell, t.file, seed] (native ++ nativeHooks src ++ cc)
    sdk (some t.locale) bootstrapShell

structure BuildEnv where
  src : Sources
  tools : Output
  stdenv : Output

private def emptyLists := ["buildInputs", "cmakeFlags", "configureFlags", "depsBuildBuild",
  "depsBuildBuildPropagated", "depsBuildTarget", "depsBuildTargetPropagated", "depsHostHost",
  "depsHostHostPropagated", "depsTargetTarget", "depsTargetTargetPropagated", "mesonFlags",
  "nativeBuildInputs", "patches", "propagatedBuildInputs", "propagatedNativeBuildInputs"]

private def defaults {α : Type} (fields : List (String × α)) (value : α) :=
  (emptyLists.filter fun key => !(fields.map Prod.fst).contains key).map fun key => (key, value)

/-- Stage 0 needs both conventions used by mkDerivation. Legacy builds
receive shell strings, while structured builds receive typed JSON. -/
def BuildEnv.legacy (e : BuildEnv) (name : String) (fields : Env)
    (extra : List String := []) (script := e.src.defaultBuilder) (strict := false)
    (outputs := "out" :: extra) : Plan Output :=
  let env : Env := [
    ("stdenv", e.stdenv), ("__impureHostDeps", String.intercalate " " buildDeps),
    ("__darwinAllowLocalNetworking", ""), ("__propagatedImpureHostDeps", ""),
    ("__propagatedSandboxProfile", ""), ("__sandboxProfile", ""), ("__structuredAttrs", ""),
    ("strictDeps", if strict then "1" else ""), ("doCheck", ""), ("doInstallCheck", ""),
    ("outputs", String.intercalate " " outputs)]
  let env := env.filter fun field => !(fields.map Prod.fst).contains field.1
  let job := plain name system (shell e.tools) ["-e", e.src.sourceEnv, script]
    (env ++ defaults fields "" ++ fields)
  derivation { job with extraOutputs := outputs.filter (· != "out") }

def flag (b : Bool) : Attr := .literal (.bool b)
def strings (xs : List String) : Attr := .array (xs.map fun (x : String) => .str x)
def paths (xs : List Output) : Attr := .array (xs.map fun (x : Output) => .str x)
def package (pname version : String) : Attrs := [("pname", .str pname), ("version", .str version)]

def BuildEnv.structured (e : BuildEnv) (name : String) (fields : Attrs)
    (env : Attrs := []) (parallel := false) (script := e.src.defaultBuilder)
    (fixed : Option (Method × Hash) := none) (outputs := ["out"])
    (outChecks : Attrs := []) : Plan Output :=
  let builder := shell e.tools
  let base : Attrs := [
    ("name", .str name), ("system", .str system), ("builder", .str builder),
    ("stdenv", .str e.stdenv), ("__impureHostDeps", strings buildDeps),
    ("__darwinAllowLocalNetworking", flag false), ("__propagatedImpureHostDeps", .array []),
    ("__propagatedSandboxProfile", strings [""]), ("__sandboxProfile", .str ""),
    ("strictDeps", flag true), ("doCheck", flag false), ("doInstallCheck", flag false),
    ("outputs", strings outputs), ("env", .obj env),
    ("outputChecks", .obj (outputs.map fun o => (o, .obj (if o == "out" then outChecks else []))))]
  let jobs := if parallel then ["enableParallelBuilding", "enableParallelChecking",
    "enableParallelInstalling"].map (·, flag true) else []
  let base := (base ++ jobs).filter fun x => !(fields.map Prod.fst).contains x.1
  derivation {
    name, system, builder, fixed, extraOutputs := outputs.filter (· != "out")
    args := ["-e", e.src.sourceEnv, script]
    structuredAttrs := some (base ++ defaults fields (.array []) ++ fields ++ env)
  }

end
end Nixpkgs.Darwin
