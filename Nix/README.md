# A Lean frontend for the Nix store

[GNU Hello](Nixpkgs/Hello.lean) is a Lean package definition. It creates a fixed-output fetch for the source archive and a second derivation that builds and tests the package. Lean generates both recipes. The caller can bootstrap a Darwin build environment in Lean, supply existing tool paths or import an environment from a Nix expression.

The [general evaluator](#how-the-package-compiler-works) resolves dependencies on demand. The [specialized evaluator](#target-architecture) resolves them when Lake builds the package set.

## Two libraries

- [`import Nix`](Nix.lean) provides the eDSL and the store backend. [`Nix.Plan`](Nix/Plan.lean) describes a sequence of recipe requests. Each step receives an `Output` that later recipes can reference.
- [`import Nixpkgs`](Nixpkgs.lean) provides the package set. [Package.lean](Nixpkgs/Package.lean) uses `Nix.Plan` to define `fetchurl`, `Package`, and `StdEnv.mkDerivation`. The choice of Bash, the `stdenv` setup script, and the build phases belongs here.

[Main.lean](Main.lean) compiles the requested package names into one plan and runs it with `Nix.register`. [Tests.lean](Nix/Tests.lean) runs it with deterministic store responses. Both libraries can be built separately from the repository root.

```sh
lake build Nix
lake build Nixpkgs
lake build
lake test
```

## Target architecture

**Write packages once in Lean and compile the entire package set into an evaluator.** The package author writes ordinary Lean. Lake compiles and runs [a generator](Generate.lean), then compiles its output into a second executable. The caller chooses the roots when running that executable.

```text
Lean package definitions
    │  Lean builds the generator
    ▼
Generator
    ├─ Definitions → typed schedule of recipe jobs
    └─ typed schedule → specialized Lean source
    │  Lean builds the evaluator
    ▼
Evaluator + source tree + package names
    └─ selected .drv paths and optional trace of .drv contents
```

Both compiler stages are ordinary functions. The [first](Nixpkgs/Codegen/Schedule.lean) resolves references and assigns each dependency a bounded slot in the schedule. Its [interpreter](Nixpkgs/Codegen/Interpret.lean) gives the intermediate representation a meaning independent of source generation. The [second](Nixpkgs/Codegen/Lean.lean) emits Lean functions that call their producers directly, plus a sorted index of entry points. A different backend could consume the same schedule.

The generated evaluator uses the same [recipe lowering](Nix/Recipe.lean) and [read-only store model](Nix/ReadOnly.lean) as the general evaluator. Unlike the proposed [systems language targeting MLIR](../README.md#how-far-does-a-proof-reach), here the program we want to run quickly is itself a compiler of packages into derivations.

### Query the generated package set

From the repository root on Apple Silicon, with the Apple command line tools and Nix available, run

```sh
lake build specialized bootstrapBench
src=$(.lake/build/bin/bootstrapBench --source)
.lake/build/bin/specialized --list
.lake/build/bin/specialized "$src" stage1.libpng stage1.zlib
.lake/build/bin/specialized "$src" stage4.stdenv --trace
```

The generator consumes the [Darwin declarations](Nixpkgs/Darwin/Catalog.lean) with symbolic sources and parameters. It has no Nix evaluation step. Inspect its output in `.lake/build/generated/GeneratedCatalog.lean`. All 503 names are available in one binary. The program validates the whole selection before starting any work, preserves request order and shares each producer within a query.

For example, [libpng](Nixpkgs/Darwin/Stage1/Compression.lean) uses the `dev` output of zlib. The generator knows which function to call and which sibling to select. At runtime the evaluator computes zlib's actual paths and retains the dependency on its named output. Requesting libpng reaches 32 jobs, even if the caller also asks for zlib. Requesting the final stdenv reaches all 503.

| Fixed when generating the evaluator | Supplied or computed at runtime |
| --- | --- |
| Declarations, platform, dependency edges and output selections | Requested roots, store directory and source tree |
| Recipe literals and locations of local sources | Source paths, SDK metadata and actual producer outputs |
| Direct calls and shared cache slots | Rendering, serialization and hashing of the requested closure |

A fixed-output archive already has a declared hash. Local patches and hooks have their own store identities. The pin on the whole Nixpkgs checkout does not give their individual hashes. The evaluator reads those inputs on demand, once per query. It discards derivation bytes after computing paths unless asked to print a trace. It never registers or realizes a derivation.

Use the general evaluator for graph-changing overrides, or rebuild the catalog after changing the declarations. The generator currently supports the Darwin templates. It rejects embedded store paths, imported producer outputs and compound literal JSON. Use symbolic sources and template arrays or objects when generating code.

### What changes after a source edit?

With a pinned configuration, a repository's changing files can be the only
dynamic input to a package. The compiled program contains the recipe templates
and dependency choices. It computes fresh derivations for each invocation.
This distinction is observable in the Darwin catalog.

In a temporary copy of the input files, appending a newline to
`development/libraries/zlib/mingw-shared.patch` changed 2 of the 32 derivation
paths for libpng and 290 of the 503 for stdenv. The same edit to
`stdenv/generic/setup.sh` changed 29 and 500 respectively. Both experiments
used the same executable and the same logical store directory before and
after each edit. The general and generated Lean traces agreed byte for byte.
These are counts of changed paths. Both evaluators still computed every
reachable job on each invocation.

### What is verified

The goal is equality of the recipe stream and selected results for every supported input. The shared [Program and Pass library](../MetaCompilation/Program.lean) proves that composing generators and applying a sound optimization preserves their semantics. The [reference pass](Nixpkgs/Codegen/Reference.lean) fuses interpolation and extraction of fragments. Its proof covers missing siblings as well as successful selections. The schedule's interpreter agrees with direct execution of its instantiated schedule.

The complete translation from definitions to slots, the Lean source printer and native execution still rely on tests. Run `lake exe catalogTests` to compare the general plan, interpreted schedule and emitted code with deterministic handlers, including two store directories, shared and repeated roots, and an invalid selection. The [Darwin benchmark](bench/README.md) also compares the generated bytes against upstream Nixpkgs.

## Bootstrap Darwin from Lean

Lean reproduces the [complete Darwin stdenv](#final-darwin-stdenv) on `aarch64-darwin`. The first checkpoint is the closure of the first compiler-equipped environment in [Nixpkgs at 478c8314](https://github.com/NixOS/nixpkgs/blob/478c8314389ef60a6286b825d8ab363ab62f73bd/pkgs/stdenv/darwin/default.nix). The compatibility target is **the same 27 store paths and byte-identical `.drv` files**. The selected Nixpkgs configuration has no overlays or user overrides. This target was tested with Nix 2.35.6.

From the repository root, register the closure and print the stage-1 derivation path.

```sh
lake build
.lake/build/bin/metacompilation bootstrap
```

Registration fetches the pinned Nixpkgs source tree if needed and adds source files to the store. It leaves the derivation outputs unrealized. The two binary seeds are the upstream unpacker and bootstrap tools archive. Their URLs and hashes are part of the generated recipes.

1. [Sources](Nixpkgs/Darwin/Sources.lean) imports the pinned builder scripts, setup hooks, patches and SDK metadata as data. [Environment](Nixpkgs/Darwin/Environment.lean) defines both seed fetches, the unpack step and the two stage-0 environments. Stage 0 has a shell and build phases. It has no default C compiler.
2. [The bootstrap graph](Nixpkgs/Darwin.lean) shares those inputs across [GNU config, hooks and the Apple SDK](Nixpkgs/Darwin/Packages.lean) and [the LLVM tools and wrappers](Nixpkgs/Darwin/Compiler.lean). The Clang wrapper references both `out` and `lib` from one producer.
3. The plan assembles `bootstrap-stage1-stdenv-darwin` from the wrapped compiler, SDK, locale, GNU config and hooks. This is the first environment with a compiler. Later stages that rebuild the toolchain are outside this closure.

To check compatibility, run the optional test with access to the Nix store.

```sh
lake test -- --bootstrap
```

The test evaluates the upstream Nix expressions. It finds stage 1 through the upstream bootstrap chain, registers it in a temporary store with the same logical store directory, and compares every file in its derivation closure to the Lean registrations. A missing, extra, renamed or byte-different derivation fails the test. No package build is required.

The [shell phase templates](Nixpkgs/Darwin/phases/) preserve upstream script text, including whitespace. Lean renders the fetcher’s mirror script from [lists of URLs](Nixpkgs/Darwin/Mirrors.lean). These sources are covered by the [Nixpkgs license](Nixpkgs/Darwin/COPYING). The templates use named substitutions for references. Lean supplies the references and derives their input contexts as it constructs each recipe. The compatibility check covers this pin and configuration. It establishes neither a proof for arbitrary revisions nor reproducibility of realized outputs.

### Select pinned stage-1 packages

[Stage1.packages](Nixpkgs/Darwin/Stage1.lean) uses the first compiler-equipped environment to reproduce a subset of the packages needed by the Darwin `bootstrap-stage-xclang` environment. The 26 roots below share **113 derivations**, including the 27 above. They cover part of the path to the next compiler.

* `zlib`, `libpng`, `xz`, `libiconvReal` and `openssl`
* `gnum4`, `pkgconf-lite`, `coreutils`, `gnused`, `findutils` and `file`
* `perl`, `bashNonInteractive`, `ed`, `unifdef` and `tzdata`
* `pcre2`, `lzip`, `bzip2` and Apple’s `libffi`
* `gettext`, `libtool`, `texinfo`, `autoconf`, `automake` and `autoreconfHook`

The same package set API supports individual and joint selections. For example, given the bootstrap results and source files, this plan shares zlib between libpng and Perl.

```lean
open Nix Nixpkgs Nixpkgs.Darwin

def pngAndPerl (dir : StoreDir) (src : Sources) (files : Stage1.Files) (boot : Bootstrap) :
    Except String (Plan (List Output)) :=
  let pkgs := Stage1.packages dir src files boot
  (pkgs.select [.libpng, ⟨"perl"⟩]).plan
```

[Perl](Nixpkgs/Darwin/Stage1/Perl.lean) has two variants. The first builds libxcrypt and the second uses it. Both depend on the same archive and the `dev` and `out` outputs of zlib. An override that lacks a required sibling output fails when lowering the consumer.

[Bzip2](Nixpkgs/Darwin/Stage1/Compression.lean) exposes the upstream static and shared linking options. This adds a second variant to the same package set. Its source and [Autotools](Nixpkgs/Darwin/Stage1/Autotools.lean) dependencies are shared with the default variant.

```lean
def bzip2Variants (dir : StoreDir) (src : Sources) (files : Stage1.Files) (boot : Bootstrap) :
    Except String (Plan (List Output)) :=
  let variants := Stage1.packages dir src files boot fun c t => do
    let _ ← Define.named "staticBzip2"
      (c.bzip2 t.bzip2Source t.ac (enableStatic := true) (enableShared := false))
  (variants.select [⟨"bzip2"⟩, ⟨"staticBzip2"⟩]).plan
```

### Final Darwin stdenv

[`Darwin.finalPlan`](Nixpkgs/Darwin/Final.lean) generates **all 503 derivations** in the pinned `aarch64-darwin` closure, including the two seed fetches. It returns a `Nixpkgs.StdEnv`. Pass it to `Nixpkgs.PackageSet.ofStdEnv dir env` to use the rebuilt Bash and environment in a downstream package.

To run Lean on an existing pinned tree, pass its store path as `source`. The parent directory determines the logical store root. The executable computes the paths in memory and prints the final `.drv` path. Add `--trace` to print each path and its serialized derivation before the final line.

```sh
lake build bootstrapBench
source=$(.lake/build/bin/bootstrapBench --source)
.lake/build/bin/bootstrapBench "$source" --stdenv
python3 -B Nix/bench/stdenv.py --source "$source" --coverage
```

The optional `--source` lookup on the executable uses Nix to prefetch the pinned source archive. Once the tree is available, Lean needs no Nix executable or existing store derivations. [The checker](bench/stdenv.py) runs Lean with an empty `PATH` and closed standard input. Only after generation finishes does it evaluate upstream `stdenv.drvPath` with a dummy store. It walks local reference files from that root and rejects missing, extra, duplicate or byte-different derivations. The comparison requires existing reference files. Neither generation nor comparison registers or realizes packages.

#### One graph for the entire bootstrap

Darwin package functions take symbolic references (`Nixpkgs.Ref`) and declare recipes with `Define`. Each declaration records a name and a function that can construct its template. A package function can contribute several nodes, including source fetches. Identical fetch requests share one node across all stages. Fetches using different tools can have the same content hash and still need separate nodes.

[Definitions](Nixpkgs/Definitions.lean) assign each declaration a local `PackageId`. Use the `Ref` returned by `Define.recipe` within that set and its extensions. A position from an unrelated set can refer to a different producer. `Define.recipe_fresh` proves that appending a recipe preserves the previous entries and allocates the next position. The public name index maps names to bounded positions. It checks for conflicting labels when the graph is constructed, so public names remain available for selection and overrides.

[Templates](Nixpkgs/Template.lean) keep references inside `pkg!` strings and nested attributes. Linking assigns one slot to each distinct local producer in first-use order. [The first-use algorithm](Nix/Unique.lean) uses a hash set. Lean proves that it gives the same ordered list as `List.eraseDups` and that the result contains no duplicates. The slot table carries a proof that looking up each producer returns its position. All occurrences remain in the rendered strings.

The scheduler supplies concrete outputs to build a regular `Nix.Recipe`. For example, `zlib.dev` and `zlib.out` take one graph slot and retain both output names. Even two different slots can resolve to the same derivation after an override. [Recipe lowering](Nix/Recipe.lean) groups selections by actual derivation path at runtime. The [read-only backend](Nix/ReadOnly.lean) uses the ordered producer keys plus source paths as the set of store references. Package IDs stay inside Nixpkgs.

`Darwin.finalGraph` starts with a table of 113 names and producer functions for the seeds and first package collection. Building this table still runs declaration code, including preparation of some recipe fields. The first lookup outside the table adds the remaining declarations once, sharing the same fetches. Source collection is separate and still eager.

The scheduler calls a producer on its first visit to a key. That constructs the template, discovers its dependencies and links a node. For `stage1.libpng` this happens 32 times, including the 27 bootstrap derivations. A second reference reuses the scheduled slot. A separate call to `schedule` starts a fresh traversal.

`Darwin.compileFinal` schedules one root, `stage4.stdenv`, and retrieves the rebuilt Bash from the same schedule. The names `stage1.zlib` and `stage2.zlib` distinguish two uses of the same function. The scheduler treats them as ordinary keys and follows the dependencies between them and their consumers. There are no stage barriers.

For example, inspect a selection or replace one producer before compiling the final environment.

```lean
open Nix Nixpkgs Nixpkgs.Darwin

def inspectPng (dir : StoreDir) (src : Sources) (files : FinalFiles) : Except String (List String) := do
  let graph ← finalGraph dir src files
  let program ← (graph.schedule ["stage1.libpng"]).mapError toString
  return program.schedule.order  -- 32 producers, including the seeds

def withBash (dir : StoreDir) (src : Sources) (files : FinalFiles) (bash : Output) :
    Except String (Plan (Except String StdEnv)) := do
  let graph ← finalGraph dir src files
  compileFinal (graph.insert "stage2.bash" (.imported bash))
```

The declarations follow the Darwin bootstrap stages.

1. [Native tools](Nixpkgs/Darwin/Native.lean) extend stage 1 with signing tools, SQLite, [Python](Nixpkgs/Darwin/Python.lean), Meson and the first set of [Darwin libraries](Nixpkgs/Darwin/Apple.lean). Lean generates the [Xcode property lists](Nixpkgs/Darwin/SDK/Plist.lean) and assembles the SDK.
2. [The intermediate Clang and stage 2](Nixpkgs/Darwin/Stage2.lean) rebuild [LLVM](Nixpkgs/Darwin/LLVM.lean), its runtimes, Bash and the SDK. A smaller SDK breaks the cycle between zlib and xcbuild.
3. [Stage 3](Nixpkgs/Darwin/Stage3.lean) rebuilds the compiler and tools against the second SDK and retains the earlier runtimes.
4. [Stage 4](Nixpkgs/Darwin/Stage4.lean) assembles the GNU tools, pkg-config, LLD and wrappers. [The final recipe](Nixpkgs/Darwin/Stage4/Environment.lean) specifies command search order, allowed outputs and exclusion of the original bootstrap tools.

[`lake test`](Nix/Tests.lean) runs the plan at three logical store roots with synthetic source paths and fresh producer identities. It compares the edges of every scheduled node with the emitted recipe, checks reachability and ordering, rejects a cross-stage cycle, and verifies that a Bash override reaches later consumers. A downstream GNU Hello recipe uses the resulting Bash and `stdenv`. The byte comparison is a separate test for the pinned configuration.

### Measuring the port

A port implements the package function in Lean for the pinned native `aarch64-darwin` configuration. Lean chooses inputs, applies overrides, interpolates references and constructs the recipe. It can use upstream source data such as hashes, patches, shell scripts and SDK metadata. Each counted derivation must have a Lean recipe. Imported prerequisites contribute zero to the count.

To check stage 1 on Apple Silicon, build the read-only executable and pass the upstream attribute names. With no names the checker selects all 26 roots.

```sh
lake build bootstrapBench
python3 -B Nix/bench/check.py openssl
python3 -B Nix/bench/check.py --bytes
python3 -B Nix/bench/check.py --coverage
```

[The checker](bench/check.py) compares the computed paths with a fresh upstream evaluation using a dummy store. The optional `--bytes` check walks existing local reference files and requires the entire closure to match byte for byte. It fails if any reference file is unavailable. Pass `--source /path/to/pinned/store/tree` to reuse a prefetched tree. Neither check registers or realizes the selected packages.

The stage-1 checker runs Lean first with an empty `PATH` after source acquisition. Only then does it evaluate Nixpkgs for comparison. With local reference files, `--coverage` counts byte-verified paths in the upstream closures, counting each shared derivation once.

The 113 stage-1 derivations are a subset of the final closure. Run `stdenv.py --coverage` to count the unique paths shared with six release jobs. These counts include source fetches, hooks and distinct package variants.

| Pinned Darwin goal | Byte-verified in Lean | Remaining |
| --- | ---: | ---: |
| Final `stdenv` | 503 of 503 | 0 |
| `stdenv`, `git`, `python3`, `nix`, `go` and `cargo` together | 503 of 1,439 | 936 |

For a new port, put the recipe and its source pins in a [stage-1 module](Nixpkgs/Darwin/Stage1/). Declare direct inputs in the [package set](Nixpkgs/Darwin/Stage1.lean) and any local patches in [Files.collect](Nixpkgs/Darwin/Stage1/Environment.lean). Keep variants that share a source or break a dependency cycle together. Check the new root on its own before testing the combined set.

### Compare evaluator speed

Run `Nix/bench/run.sh --stdenv` on Apple Silicon to compare the final Darwin environment across Lean, Nix, Lix, Brix, iets and fix. Omit `--stdenv` for the first compiler-equipped environment, use `--stage1` for the 26 packages or `--packages openssl file` for a selection. The [benchmark harness](bench/README.md) computes the paths in memory and discards the derivations. Tool builds and source acquisition happen before timing.

### Use the stage-1 environment

```lean
import Nixpkgs

def main : IO Unit := do
  let (dir, boot) ← Nixpkgs.Darwin.bootstrap
  let pkgs := boot.packages dir
  let out ← pkgs.zlib.register
  IO.println (out.drv.val.path dir)
```

The CLI equivalent is `.lake/build/bin/metacompilation bootstrap zlib`. With package names it prints the selected package derivations. These downstream examples use this project's own package recipes and are outside the 27-file comparison.

## Use the package set

Use `pkgs.register do` to share dependencies across a computation. Save this as `Packages.lean` and run `lake env lean --run Packages.lean`. It registers pigz, OptiPNG and their dependencies, then prints three derivation paths. Use `nix build` to realize the outputs.

```lean
import Nixpkgs
open Nix Nixpkgs

def apps (pkgs : PackageSet) : Request pkgs (Output × Output) := do
  return (← pkgs.pigz, ← pkgs.optipng)

def main : IO Unit := do
  let pkgs ← Nixpkgs.fromExpr "(import <nixpkgs> {}).stdenv" (impure := true)
  let (pigz, png, lib) ← pkgs.register do
    let (pigz, png) ← apps pkgs
    let lib ← pkgs.zlib
    return (pigz, png, lib)
  for output in [pigz, png, lib] do
    IO.println (output.drv.val.path pkgs.dir)
```

The first request for pigz registers zlib. Both the OptiPNG branch and the later explicit request for zlib reuse that output. Each block starts fresh. For helpers, give the result type `Request pkgs α` so Lean knows which package set supplies the dependencies. The type also prevents accidentally mixing two configurations in one block.

[PackageSet](Nixpkgs/PackageSet.lean) remembers the store directory and build environment. If you already have both, use `Nixpkgs.PackageSet.ofStdEnv dir tools`. The available packages are `pkgs.hello`, `pkgs.zlib`, `pkgs.pigz`, `pkgs.libpng` and `pkgs.optipng`.

### Choosing how to run requests

- A single `pkgs.pigz.register` returns an `Output`. Separate calls to `register` can repeat work.
- A `pkgs.register do` block can branch on earlier outputs. It compiles each request as it is reached, reusing resolved nodes by name. If a later request has a missing dependency or a cycle, earlier registrations remain in the store.
- `pkgs.select [.pigz, .optipng]` checks the full selection before its first registration. It preserves order and duplicates. Use `.register` on the selection, or bind it inside a block to share work with other requests.

For pure interpretation, `pkgs.pigz.plan` returns `Except String (Plan Output)`. A whole block such as `pkgs.plan (apps pkgs)` returns `Plan (Except String (Output × Output))` because an error can depend on an earlier response. Both support deterministic recipe handlers without a Nix store.

### Add a package

A library can define a selector once and use it anywhere. This example adds a second pigz target using the existing recipe.

```lean
import Nixpkgs

def Nixpkgs.Target.myPigz : Nixpkgs.Target := ⟨"my-pigz"⟩

def exampleSet (pkgs : Nixpkgs.PackageSet) :=
  pkgs.withPackage .myPigz [.zlib] Nixpkgs.pigz

def registerExample (pkgs : Nixpkgs.PackageSet) : IO Nix.Output :=
  ((exampleSet pkgs).get .myPigz).register
```

`withPackage` returns a new set. The recipe receives the build environment followed by one output per declared dependency, in order. Lean checks the number of arguments. The package set resolves their names when you select a package, so later replacements reach earlier definitions. Selectors with the same name identify the same package.

### Replace a dependency

Use `base.withOutput .zlib dev` to supply an existing output to all consumers, including libpng. To change only pigz, use `base.withPackage .pigz [] fun env => Nixpkgs.pigz env dev`. The empty list means the function already captures its zlib input.

This example imports the environment and Nixpkgs' `zlib.dev` together. Run it with `lake env lean --run PackageSetInterop.lean` to compare the default, imported and mixed pairs of derivation paths.

```lean
import Nixpkgs

def main : IO Unit := do
  let (dir, values) ← Nix.eval "import <nixpkgs> {}" {
    impure := true
    apply := "p: { tools = (" ++ Nixpkgs.StdEnv.project ++ ") p.stdenv; zlib = p.zlib.dev; }"
  }
  let tools ← IO.ofExcept ((values.get "tools").bind Nixpkgs.StdEnv.fromValue)
  let dev ← IO.ofExcept ((values.get "zlib").bind Nix.Value.asOutput)
  let base := Nixpkgs.PackageSet.ofStdEnv dir tools
  let imported := base.withOutput .zlib dev
  let mixed := base.withPackage .pigz [] fun env => Nixpkgs.pigz env dev
  for pkgs in [base, imported, mixed] do
    for out in ← (pkgs.select [.pigz, .optipng]).register do
      IO.println (out.drv.val.path dir)
```

## Import a Nix expression

[`Nix.eval`](Nix/Eval.lean) invokes the Nix CLI and returns the evaluator's store directory and a [`Nix.Value`](Nix/Value.lean). This is an optional IO step before constructing a pure plan. The following example imports one named output and uses it in a build string.

```lean
import Nix

def includeDir : IO (Nix.StoreDir × Nix.BuildString) := do
  let (dir, value) ← Nix.eval "(import <nixpkgs> {}).zlib.dev" { impure := true }
  let dev ← IO.ofExcept value.asOutput
  return (dir, nix!"{dev}/include")
```

Inspect a result directly from the command line with `eval`.

```sh
.lake/build/bin/metacompilation eval 'let twice = x: x + x; in { result = twice 21; }'
.lake/build/bin/metacompilation eval --impure '(import <nixpkgs> {}).zlib.dev'
```

Use trusted expressions. Source is passed to `nix eval` as a separate argument. The `--impure` flag allows lookups such as `<nixpkgs>` and access to local paths. Evaluation can register derivations and copy paths to the store. For inspection, `{ readOnly := true }` in Lean requests read-only evaluation.

- Scalars, lists and attribute sets become Lean values. Select a finite result before importing a large or recursive set. Apply functions in Nix, either in the expression or via the `apply` option.
- A derivation becomes an `Output` with its producer, selected output name and store path. This requires a statically known output path. A Nix path becomes a store input.
- Strings keep their [Nix string context](https://nix.dev/manual/nix/2.35/language/string-context). `asBuildString` preserves those dependencies even if the path text has disappeared. `asString` accepts only plain strings. Use the returned store directory for lowering, since imported text can contain absolute paths.
- Deep references such as `pkg.drvPath` retain their `allOutputs` context. Recipe lowering rejects these until it can expand the build closure.

## Build GNU Hello

With Nix 2.35 and `nix-command` enabled, supply an expression that evaluates to a Nixpkgs `stdenv`.

```sh
drv=$(.lake/build/bin/metacompilation hello --impure --expr '(import <nixpkgs> {}).stdenv')
out=$(nix build --no-link --print-out-paths "$drv^out")
"$out/bin/hello"
```

[The Nixpkgs adapter](Nixpkgs/Interop.lean) selects the system, shell and environment in one evaluation. The resulting recipe depends on the shell and environment producers. The expression can choose a different Nixpkgs revision or a customized `stdenv`.

### Using explicit store paths

To skip expression evaluation in the frontend, set `bashRoot` and `stdenvRoot` to existing store roots. If needed, obtain them once with flakes enabled.

```sh
bashRoot=$(nix build --no-link --print-out-paths 'nixpkgs#bash^out')
stdenvRoot=$(nix build --no-link --print-out-paths 'nixpkgs#stdenv^out')
```

With those two inputs, the frontend prints the registered `.drv` path. Registration and building are separate operations.

```sh
drv=$(.lake/build/bin/metacompilation hello "$(nix config show system)" "$bashRoot" "$stdenvRoot")
nix derivation show --recursive "$drv"
out=$(nix build --no-link --print-out-paths "$drv^out")
"$out/bin/hello"
```

In this mode the CLI infers the store directory from the Bash root and records both roots as source inputs. That changes derivation identity compared with imported producer references. The supplied roots and the configured Nix store must share that directory. The CLI checks paths returned by Nix against it. The example was tested on `aarch64-darwin` with Nix 2.35.6. Its hash and Darwin linker flag follow the [Nixpkgs GNU Hello recipe](https://github.com/NixOS/nixpkgs/blob/nixos-25.05/pkgs/by-name/he/hello/package.nix).

## Compose packages

[The pigz recipe](Nixpkgs/Pigz.lean) takes a zlib `Output` as an argument. The caller chooses where that output comes from. Here the caller registers [our zlib](Nixpkgs/Zlib.lean) first.

```lean
import Nixpkgs

def compression (tools : Nixpkgs.StdEnv) : Nix.Plan Nix.Output := do
  let zlib ← Nixpkgs.zlib tools
  Nixpkgs.pigz tools zlib
```

The binding makes an output available. Using it in `buildInputs := [zlib]` creates the dependency. To share a library across multiple consumers, bind it once and pass the same output to each. Nix can register the whole plan before building anything.

Use `buildInputs` for libraries used by the package and `nativeBuildInputs` for tools that run during the build. Both take explicit outputs. Lean proves that [the conversion to a build string](Nixpkgs/Package.lean) renders their paths in order, separated by spaces, and preserves each producer and output name. Empty lists omit the corresponding environment variable. The caller currently selects outputs and platforms explicitly.

Build the composed plan and check that a file survives compression and decompression.

```sh
drv=$(.lake/build/bin/metacompilation pigz --impure --expr '(import <nixpkgs> {}).stdenv')
out=$(nix build --no-link --print-out-paths "$drv^out")
"$out/bin/pigz" -c Nix/README.md | "$out/bin/unpigz" -c | cmp Nix/README.md -
```

The `zlib` command also registers the library on its own. The pigz archive comes from the MacPorts mirror with the [upstream SHA-256](https://zlib.net/pigz/).

## How the package compiler works

Pass several targets to share dependencies. The CLI prints one derivation path per argument, in order. Repeated targets return the same path.

```sh
.lake/build/bin/metacompilation pigz optipng zlib pigz --impure --expr '(import <nixpkgs> {}).stdenv'
```

[The default package set](Nixpkgs/PackageSet.lean) connects ordinary Lean functions by name. A [graph](Nixpkgs/Graph.lean) is a pure lookup function `String → Except String (Option Node)`. A missing key returns `.ok none`. A failure to construct or link a definition returns `.error` with a diagnostic. A node contains its ordered dependency names and a builder that takes their outputs. The `leaf`, `one` and `two` helpers cover common arities. For example, `.two "zlib" "libpng" (optipng tools)` passes the zlib output first. For arbitrary arity, `Fin deps.length` restricts the builder to valid argument positions.

```text
zlib ──┬──▶ pigz
       ├──▶ libpng ──┐
       └─────────────┴──▶ OptiPNG
```

The compiler runs in two stages. You can inspect the schedule before constructing a single recipe.

```lean
import Nixpkgs
open Nix Nixpkgs

def inspect (tools : StdEnv) : Except Graph.Error (List String) := do
  let program ← (packages tools).schedule ["pigz", "optipng", "zlib", "pigz"]
  return program.schedule.order
```

1. `Graph.schedule` looks up only reachable nodes, traversing targets and dependency lists from left to right. Missing names and cycles report the offending path before any recipe is registered. The reachable graph must be finite. The example schedules `[zlib, pigz, libpng, optipng]` with result slots `[1, 3, 0, 1]`.
2. `Program.toPlan` emits a single plan. Each scheduled node receives outputs from earlier slots. A node may issue multiple requests, such as a fetch and a build, or none for an imported output. Sharing is by node name. Two different names can run the same recipe twice.

`Graph.compile` combines these stages. Within a registration block, the compiler records each scheduled name and its corresponding output slot. Subsequent requests treat cached outputs as imported leaves, so traversal stops at previously resolved dependencies.

The graph describes dependencies between package functions. Dependencies within a function, such as the source fetch, remain in its plan. An optional Nix evaluation to obtain the environment precedes graph compilation.

Lean checks that all argument slots precede their consumer. `Program.run_toPlan` proves that interpreting the emitted plan agrees with direct execution of the schedule for any lawful handler monad. [Tests](Nix/Tests.lean) compare the full sequence of registration JSON values and the selected results with hand-written plans. The earlier [Compression](Nixpkgs/Compression.lean) record remains available for direct composition. `Graph.reachable_congr` proves that two graphs agreeing on every reachable key in the first graph have the same reachable set. The connection between this relation and the scheduler, including exactly-once traversal, still relies on tests. The caller remains responsible for selecting compatible outputs.

## Representation and validation

[Path.lean](Nix/Path.lean) separates the [store directory and basename](https://nix.dev/manual/nix/2.35/store/store-path.html). `ValidBase` is a decidable proposition. A `StorePath` carries a basename and evidence of its syntactic validity. Rendering takes a `StoreDir`. A valid basename alone tells us nothing about whether the object exists or can be moved between stores.

[Nix32.lean](Nix/Nix32.lean) proves that folding any digest to 20 bytes and encoding it produces 32 characters from the Nix alphabet. `validStoreBase_iff` reduces validity of the generated basename to validity of the name alone. The [read-only backend](Nix/ReadOnly.lean) reuses the checked derivation's output and `.drv` name proofs through `StorePath.ofDigest` and `DrvPath.ofDigest`. Lean erases these proofs. Raw source and text names still get checked, and `StorePath.ofDigestChecked_eq_ofBase` proves this agrees with parsing the entire generated basename. The proofs cover syntax. Tests check digit order, folding and byte agreement with upstream Nixpkgs.

[Derivation.lean](Nix/Derivation.lean) models [Nix derivation JSON v4](https://nix.dev/manual/nix/2.35/protocols/json/derivation/) and the [Nix 2.35.6 output rules](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/derivations.cc#L755-L809). The output constructors cover input-addressed, deferred, fixed, floating and impure outputs. A fixed derivation has exactly one output named `out`. Floating outputs share an algorithm. `DrvInput.via` describes a path through the dynamic input tree. Multiple selections of one producer merge during encoding.

1. Construct a `DerivationSpec` with explicit inputs, outputs, attributes and build fields.
2. `spec.check` returns a `Derivation` carrying a proof of `spec.Valid` or an error. `check_iff` proves agreement with this local predicate. It covers structural invariants such as output names, uniqueness and compatible hash methods.
3. [Json.lean](Nix/Json.lean) encodes the checked object. `registrationJson` also fills in missing empty output slots before Nix computes paths.
4. [Store.lean](Nix/Store.lean) provides `checkWithStore` for a dry run and `registerDerivation` to register it. Both use [nix derivation add](https://nix.dev/manual/nix/2.35/command-ref/new-cli/nix3-derivation-add). Store-dependent checks include computed output paths and feature support. Acceptance does not guarantee that the build will succeed.

[Recipe.lean](Nix/Recipe.lean) defines recipes with a primary `out` and optional named outputs. Use `output.select? "lib"` to select a sibling. Strings track dependencies in shell fields and nested structured attributes. For example, `nix!"{bash}/bin/bash"` renders a path and records the source input. An interpolated `Output` records its producer and selected output name. Literal text carries no dependencies.

Lean proves that concatenation preserves rendering and inputs, and that recipe dependency collection finds exactly the explicit references in the builder, arguments, environment values and structured attributes. Equivalence to the Nix implementation, JSON encoding and build execution remain unproved.

## Optional Nix tests

Run `lake test -- --eval` to exercise the real evaluator in read-only mode with local expressions and no Nixpkgs dependency.

The store test uses a nondefault store directory and two dry runs. It checks that Nix accepts a multi-output derivation and rejects an inconsistent output binding.

```sh
NIX_STORE_DIR=/opt/alternate/store lake test -- --store /opt/alternate/store
```
