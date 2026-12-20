module

public import Nixpkgs.Darwin.Sources
public import Nixpkgs.Package
public import Nixpkgs.Definitions

open Nix
namespace Nixpkgs.Darwin

public section

abbrev Env := List (String × TemplateString)
abbrev Attrs := List (String × TemplateAttr)

def system := "aarch64-darwin"
def llvmVersion := "21.1.8"
def envVersion := "26.05pre-git"

private def hostDeps := ["/bin/sh", "/usr/lib/libSystem.B.dylib", "/usr/lib/system/libunc.dylib"]
private def buildDeps := hostDeps ++ ["/dev/zero", "/dev/random", "/dev/urandom", "/bin/sh"]

def join (sep : TemplateString) : List TemplateString → TemplateString
  | [] => ""
  | [x] => x
  | x :: y :: ys => x ++ sep ++ join sep (y :: ys)

/-- Splice store references into literal shell fragments, retaining their contexts. -/
def phase (text : String) (vars : Env) : TemplateString :=
  vars.foldl (fun acc (key, value) => ⟨acc.parts.flatMap fun
    | .text s => (join value ((s.splitOn ("@" ++ key ++ "@")).map (fun (x : String) => (x : TemplateString)))).parts
    | ref => [ref]⟩) (text : TemplateString)

private def plain (name platform : String) (builder : TemplateString) (args : List TemplateString)
    (env : Env) : RecipeTemplate :=
  { name, system := platform, builder, args
    env := [("name", (name : TemplateString)), ("system", (platform : TemplateString)), ("builder", builder)] ++ env }

def seed (name : String) (hash : Hash) (unpack : Bool) : Define Ref :=
  Define.fetch name (.array [.str hash.sri, .literal (.bool unpack)]) fun _ =>
  let base := "http://tarballs.nixos.org/stdenv/aarch64-apple-darwin/d8657587c0c1ce2191b4b489299c386b5b7148c6/"
  let url := base ++ (if unpack then "unpack.nar.xz" else name)
  let job := plain name "builtin" "builtin:fetchurl" [] [
    ("url", url), ("urls", url), ("preferLocalBuild", "1"), ("executable", ""),
    ("impureEnvVars", "http_proxy https_proxy ftp_proxy all_proxy no_proxy"),
    ("unpack", if unpack then "1" else ""), ("outputHash", hash.sri), ("outputHashAlgo", ""),
    ("outputHashMode", if unpack then "recursive" else "flat")]
  { job with fixed := some (if unpack then .nar else .flat, hash) }

def bootstrapTools (unpack archive : Ref) : Define Ref :=
  Define.recipe "bootstrap-tools" fun _ =>
  -- Nix's placeholder for the output named "out", independent of the store directory.
  let placeholder : TemplateString := "/1rz4g4znpzjwh1xymhjpm42vipw92pr73vdgl6xs1hycac8kf2n9"
  plain "bootstrap-tools" system (pkg!"{unpack}/bin/bash")
    [pkg!"{unpack}/bootstrap-tools-unpack.sh", archive]
    [("PATH", pkg!"{placeholder}/bin:{unpack}/bin"), ("__impureHostDeps", String.intercalate " " hostDeps)]

def shell (tools : Ref) : TemplateString := pkg!"{tools}/bin/bash"

/-- Only the next environment adds the wrapped compiler, SDK and GNU config. -/
structure ToolchainOf (α : Type) where
  cc : α
  sdk : α
  locale : α
  updateConfig : α
  config : α

abbrev Toolchain := ToolchainOf Ref

/-- The last step of stdenv/generic/default.nix, shared across Darwin stages. -/
def mkEnvironment (src : Sources) (name : String) (bash : Ref)
    (initial native build : List TemplateString) (locale : Option Ref)
    (bootstrapShell : Bool) (allowed : Option (List TemplateString) := none)
    (disallowed : List TemplateString := []) (stageHook := true) : Define Ref :=
  Define.recipe name fun _ =>
  let bootstrap : TemplateString := if bootstrapShell then
    "# Don't patch #!/interpreter because it leads to retained\n# dependencies on the bootstrapTools in the final stdenv.\ndontPatchShebangs=1\n"
    else ""
  let common : TemplateString := r##"export NIX_ENFORCE_NO_NATIVE=${NIX_ENFORCE_NO_NATIVE-1}
export NIX_ENFORCE_PURITY=${NIX_ENFORCE_PURITY-1}
export NIX_IGNORE_LD_THROUGH_GCC=1

stripDebugFlags="-S" # llvm-strip does not support "-p" for Mach-O
"##
  -- The intermediate stage function also appends its empty extra pre-hook.
  let extra : TemplateString := if stageHook then "\n" else ""
  let localeHook : TemplateString := match locale with
    | none => ""
    | some o => pkg!"export PATH_LOCALE={o}/share/locale\n"
  let tail : TemplateString := "export NIX_DONT_SET_RPATH_FOR_BUILD=1\nexport NIX_DONT_SET_RPATH=1\nexport NIX_NO_SELF_RPATH=1\nexport MACOSX_DEPLOYMENT_TARGET=14.0\n"
  let limits : Env := allowed.toList.map fun paths =>
    ("allowedRequisites", join " " (paths ++ native ++ build))
  plain name system (shell bash) ["-e", src.builder] (limits ++ ([
    ("__impureHostDeps", String.intercalate " " hostDeps), ("__sandboxProfile", ""),
    ("pname", name), ("version", envVersion), ("disallowedRequisites", join " " disallowed),
    ("setup", src.setup), ("shell", shell bash), ("initialPath", join " " initial),
    ("preHook", bootstrap ++ common ++ extra ++ localeHook ++ tail),
    ("defaultBuildInputs", join " " build), ("defaultNativeBuildInputs", join " " native)] : Env))

def nativeHooks (src : Sources) : List TemplateString :=
  src.hooks.map (fun (p : StorePath) => (p : TemplateString))

def environment (src : Sources) (tools : Ref) (name : String)
    (next : Option Toolchain := none) (noCC := false) : Define Ref :=
  let hooks := nativeHooks src
  let (native, inputs, locale) : List TemplateString × List TemplateString × Option Ref := match next with
    | none => (hooks, [], none)
    | some t => ([(t.updateConfig : TemplateString), t.config] ++ hooks ++
        (if noCC then [] else [(t.cc : TemplateString)]), (if noCC then [] else [t.sdk]), some t.locale)
  mkEnvironment src name tools [tools, "", tools] native inputs locale true

/-- At each transition the previous shell, file and locale initialize the
builder. The no-CC variant omits both the compiler and the SDK. -/
structure Transition where
  shell : Ref
  file : Ref
  locale : Ref
  update : Ref
  config : Ref

def Transition.make (t : Transition) (src : Sources) (seed : Ref) (stage : String)
    (compiler : Option (Ref × Ref)) (bootstrapShell : Bool) (builder := t.shell) : Define Ref :=
  let native : List TemplateString := [t.update, t.config]
  let name := "bootstrap-" ++ stage ++ "-stdenv-darwin" ++ if compiler.isNone then "-no-cc" else ""
  let cc := compiler.toList.map fun pair => (pair.1 : TemplateString)
  let sdk := compiler.toList.map fun pair => (pair.2 : TemplateString)
  mkEnvironment src name builder [t.shell, t.file, seed] (native ++ nativeHooks src ++ cc)
    sdk (some t.locale) bootstrapShell

structure BuildEnv where
  src : Sources
  tools : Ref
  stdenv : Ref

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
    (outputs := "out" :: extra) : Define Ref :=
  Define.recipe name fun _ =>
  let env : Env := [
    ("stdenv", e.stdenv), ("__impureHostDeps", String.intercalate " " buildDeps),
    ("__darwinAllowLocalNetworking", ""), ("__propagatedImpureHostDeps", ""),
    ("__propagatedSandboxProfile", ""), ("__sandboxProfile", ""), ("__structuredAttrs", ""),
    ("strictDeps", if strict then "1" else ""), ("doCheck", ""), ("doInstallCheck", ""),
    ("outputs", String.intercalate " " outputs)]
  let env := env.filter fun field => !(fields.map Prod.fst).contains field.1
  let job := plain name system (shell e.tools) ["-e", e.src.sourceEnv, script]
    (env ++ defaults fields "" ++ fields)
  { job with extraOutputs := outputs.filter (· != "out") }

def flag (b : Bool) : TemplateAttr := .literal (.bool b)
def strings (xs : List String) : TemplateAttr := .array (xs.map fun (x : String) => .str x)
def paths (xs : List Ref) : TemplateAttr := .array (xs.map fun (x : Ref) => .str x)
def package (pname version : String) : Attrs := [("pname", .str pname), ("version", .str version)]

def BuildEnv.structuredRecipe (e : BuildEnv) (name : String) (fields : Attrs)
    (env : Attrs := []) (parallel := false) (script := e.src.defaultBuilder)
    (fixed : Option (Method × Hash) := none) (outputs := ["out"])
    (outChecks : Attrs := []) : RecipeTemplate :=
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
  {
    name, system, builder, fixed, extraOutputs := outputs.filter (· != "out")
    args := ["-e", e.src.sourceEnv, script]
    structuredAttrs := some (base ++ defaults fields (.array []) ++ fields ++ env)
  }

def BuildEnv.structured (e : BuildEnv) (name : String) (fields : Attrs)
    (env : Attrs := []) (parallel := false) (script := e.src.defaultBuilder)
    (outputs := ["out"]) (outChecks : Attrs := []) : Define Ref :=
  Define.recipe name fun _ => e.structuredRecipe name fields env parallel script none outputs outChecks

end
end Nixpkgs.Darwin
