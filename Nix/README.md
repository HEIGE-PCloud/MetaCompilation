# A Lean frontend for the Nix store

[GNU Hello](Nixpkgs/Hello.lean) is a Lean package definition. It creates a fixed-output fetch for the source archive and a second derivation that builds and tests the package. Lean generates both recipes. The caller can bootstrap a Darwin build environment in Lean, supply existing tool paths or import an environment from a Nix expression.

## Two libraries

- [`import Nix`](Nix.lean) provides the eDSL and the store backend. [`Nix.Plan`](Nix/Plan.lean) describes a sequence of recipe requests. Each step receives an `Output` that later recipes can reference.
- [`import Nixpkgs`](Nixpkgs.lean) provides the package set. [Package.lean](Nixpkgs/Package.lean) uses `Nix.Plan` to define `fetchurl`, `Package`, and `StdEnv.mkDerivation`. The choice of Bash, the `stdenv` setup script, and the build phases belongs here.

[Main.lean](Main.lean) compiles the requested package names into one plan and runs it with `Nix.register`. [Tests.lean](Tests.lean) runs it with deterministic store responses. Both libraries can be built separately from the repository root.

```sh
lake build Nix
lake build Nixpkgs
lake build
lake test
```

## Bootstrap Darwin from Lean

On `aarch64-darwin`, Lean generates the entire derivation closure of the first compiler-equipped environment in [Nixpkgs at 478c8314](https://github.com/NixOS/nixpkgs/blob/478c8314389ef60a6286b825d8ab363ab62f73bd/pkgs/stdenv/darwin/default.nix). The compatibility target is **the same 27 store paths and byte-identical `.drv` files**. The selected Nixpkgs configuration has no overlays or user overrides. This target was tested with Nix 2.35.6.

From the repository root, register the closure and print the final derivation path.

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

The [shell phase templates](Nixpkgs/Darwin/phases/) and [mirror list](Nixpkgs/Darwin/mirrors-list) preserve upstream script text, including whitespace, under the [Nixpkgs license](Nixpkgs/Darwin/COPYING). The templates use named substitutions for references. Lean supplies the references and derives their input contexts as it constructs each recipe. The compatibility check covers this pin and configuration. It establishes neither a proof for arbitrary revisions nor reproducibility of realized outputs.

### Select pinned stage-1 packages

[Stage1.packages](Nixpkgs/Darwin/Stage1.lean) uses the first compiler-equipped environment to reproduce a subset of the packages needed by the Darwin `bootstrap-stage-xclang` environment. The 13 roots below share **87 derivations**, including the 27 above. They cover part of the path to the next compiler.

* `zlib`, `libpng`, `xz`, `libiconvReal` and `openssl`
* `gnum4`, `pkgconf-lite`, `coreutils`, `gnused`, `findutils` and `file`
* `perl` and `bashNonInteractive`

The same package set API supports individual and joint selections. For example, given the bootstrap results and source files, this plan shares zlib between libpng and Perl.

```lean
open Nix Nixpkgs Nixpkgs.Darwin

def pngAndPerl (dir : StoreDir) (src : Sources) (files : Stage1.Files) (boot : Bootstrap) :
    Except String (Plan (List Output)) :=
  let pkgs := Stage1.packages dir src files boot
  (pkgs.select [.libpng, ⟨"perl"⟩]).plan
```

[Perl](Nixpkgs/Darwin/Stage1/Perl.lean) has two variants. The first builds libxcrypt and the second uses it. Both depend on the same archive and the `dev` and `out` outputs of zlib. An override that lacks a required sibling output fails when lowering the consumer.

To check a port on Apple Silicon, build the read-only executable and pass the upstream attribute names. With no names the checker selects all 13 roots.

```sh
lake build bootstrapBench
python3 -B Nix/bench/check.py openssl
python3 -B Nix/bench/check.py --bytes
```

[The checker](bench/check.py) compares the computed paths with a fresh upstream evaluation using a dummy store. The optional `--bytes` check walks existing local reference files and requires the entire closure to match byte for byte. It fails if any reference file is unavailable. Pass `--source /path/to/pinned/store/tree` to reuse a prefetched tree. Neither check registers or realizes the selected packages.

For a new port, put the recipe and its source pins in a [stage-1 module](Nixpkgs/Darwin/Stage1/). Declare direct inputs in the [package set](Nixpkgs/Darwin/Stage1.lean) and any local patches in [Files.collect](Nixpkgs/Darwin/Stage1/Environment.lean). Keep variants that share a source or break a dependency cycle together. Check the new root on its own before testing the combined set.

### Final Darwin environment and five tools

[Darwin.Core](Nixpkgs/Darwin/Core.lean) provides the pinned `aarch64-darwin` package set for six release jobs. Selecting all six generates **1,439 distinct derivations**. Each row includes the dependencies of that target, so the counts overlap.

| Target | Derivations in its closure |
| --- | ---: |
| `stdenv` | 503 |
| `git` | 1,109 |
| `python3` | 604 |
| `nix` | 1,429 |
| `go` | 553 |
| `cargo` | 943 |

On Apple Silicon, compute the six paths in memory and compare them against a fresh Nix evaluation.

```sh
lake build bootstrapBench
root=$(.lake/build/bin/bootstrapBench --source)
.lake/build/bin/bootstrapBench "$root" --core
python3 -B Nix/bench/check.py --source "$root" --core
```

The executable’s `--source` option can prefetch the Nixpkgs source tree. With the tree available, the Lean executable works without a Nix process. The checker uses a dummy store for the reference evaluation. Add `--bytes` when the reference files exist locally. It compares each file in the union of the closures and rejects missing, extra, duplicate or byte-different derivations.

```sh
python3 -B Nix/bench/check.py --source "$root" --core --bytes
python3 -B Nix/bench/check.py --source "$root" --core --bytes python3 go
```

#### What is specialized?

The first 87 recipes are handwritten Lean. The remaining 1,352 use a [generated catalog](Nixpkgs/Darwin/Core/recipes.json) of symbolic arguments to package functions. This is an experiment in specializing Nixpkgs ahead of time for a fixed configuration.

1. During regeneration, [specialize.nix](Nixpkgs/Darwin/Core/specialize.nix) uses scoped imports to observe calls to `derivation` and `toFile`. It records the arguments, the Nix string context and the identity of each producer. Nix evaluates conditionals, overrides and package selection at this point.
2. [specialize.py](Nixpkgs/Darwin/Core/specialize.py) substitutes symbolic references for concrete paths and factors out common defaults. It uses the Nix 2.35 verbose file hashing log to recover the original source filenames. No reference `.drv` files are read during generation. The catalog contains Nixpkgs build instructions and script text under the [upstream license](Nixpkgs/Darwin/COPYING).
3. At runtime [the Lean compiler](Nixpkgs/Darwin/Core/Recipe.lean) binds files from the source tree, resolves references to graph slots and constructs `Nix.Recipe` values. For example, `@{stage1/zlib-1.4:dev}` selects a producer's development output. A `literal:` reference computes a path without making it a derivation input. This matters for Cargo's output checks.
4. Lean builds the first 503 derivations once to obtain the final environment. It then shares those outputs across the requested packages using the regular `PackageSet` API. The [read-only backend](Nix/ReadOnly.lean) computes all output paths, ATerms and derivation paths locally.

`Core.load` takes a store directory and callbacks for source tree entries and generated texts. `catalog.packages src files` returns the bootstrap plan. The result is a package set suitable for ordinary selections.

```lean
import Nixpkgs

def developerTools (pkgs : Nixpkgs.PackageSet) : Except String (Nix.Plan (List Nix.Output)) :=
  (pkgs.select [⟨"git"⟩, ⟨"python3"⟩, ⟨"cargo"⟩]).plan
```

The generated recipes preserve the selected branch of each upstream conditional. A Lean override can replace a producer or rebind a symbolic dependency. To change upstream configuration, platform or version selection, rerun specialization and review the resulting graph. The equivalence check covers this pin and configuration only. It says nothing about the contents of realized outputs.

To reproduce the catalog from the pinned tree with Nix 2.35.6, run the following from the repository root. Omit `--check` to write it, then rebuild `bootstrapBench` and rerun the byte comparison.

```sh
python3 Nix/Nixpkgs/Darwin/Core/specialize.py --check "$root"
```

### Compare evaluator speed

Run `Nix/bench/run.sh` on Apple Silicon to compare the same stage-1 derivation path across Lean, Nix, Lix, Brix, iets and fix. Add `--stage1` for the 13 packages or `--packages openssl file` for a selection. The [benchmark harness](bench/README.md) computes the paths in memory and discards the derivations. Tool builds and source acquisition happen before timing.

### Use the resulting environment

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

[The default package set](Nixpkgs/PackageSet.lean) connects ordinary Lean functions by name. A [graph](Nixpkgs/Graph.lean) is a lookup function `String → Option Node`. A node contains its ordered dependency names and a builder that takes their outputs. The `leaf`, `one` and `two` helpers cover common arities. For example, `.two "zlib" "libpng" (optipng tools)` passes the zlib output first. For arbitrary arity, `Fin deps.length` restricts the builder to valid argument positions.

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

Lean checks that all argument slots precede their consumer. `Program.run_toPlan` proves that interpreting the emitted plan agrees with direct execution of the schedule for any lawful handler monad. [Tests](Tests.lean) compare the full sequence of registration JSON values and the selected results with hand-written plans. The earlier [Compression](Nixpkgs/Compression.lean) record remains available for direct composition. Reachability, absence of duplicate scheduling and correctness of graph lookup are not yet formally proved. The caller remains responsible for selecting compatible outputs.

## Representation and validation

[Path.lean](Nix/Path.lean) separates the [store directory and basename](https://nix.dev/manual/nix/2.35/store/store-path.html). `ValidBase` is a decidable proposition. A `StorePath` carries a basename and evidence of its syntactic validity. Rendering takes a `StoreDir`. A valid basename alone tells us nothing about whether the object exists or can be moved between stores.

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
