# A Lean frontend for the Nix store

[GNU Hello](Nixpkgs/Hello.lean) is a Lean package definition. It creates a fixed-output fetch for the source archive and a second derivation that builds and tests the package. Lean generates both recipes. A caller can supply existing tool paths or import a build environment from a Nix expression. The build reuses an existing Bash and Nixpkgs `stdenv`, including its `genericBuild` shell function.

## Two libraries

- [`import Nix`](Nix.lean) provides the eDSL and the store backend. [`Nix.Plan`](Nix/Plan.lean) describes a sequence of recipe requests. Each step receives an `Output` that later recipes can reference.
- [`import Nixpkgs`](Nixpkgs.lean) provides the package set. [Package.lean](Nixpkgs/Package.lean) uses `Nix.Plan` to define `fetchurl`, `Package`, and `StdEnv.mkDerivation`. The choice of Bash, the `stdenv` setup script, and the build phases belongs here.

[Main.lean](Main.lean) chooses a package and runs its plan with `Nix.register`. [Tests.lean](Tests.lean) runs it with deterministic store responses. Both libraries can be built separately from the repository root.

```sh
lake build Nix
lake build Nixpkgs
lake build
lake test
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

### Substitute a Nixpkgs dependency

The Lean zlib recipe installs headers and libraries together. For Nixpkgs' split zlib, select `dev` to get the headers. This example imports the toolchain and library together and registers the same pigz recipe with that input. Save it as `ImportedZlib.lean` and run `lake env lean --run ImportedZlib.lean` to print the resulting derivation path.

```lean
import Nix
import Nixpkgs

def main : IO Unit := do
  let (dir, pkgs) ← Nix.eval "import <nixpkgs> {}" {
    impure := true
    apply := "p: { tools = (" ++ Nixpkgs.StdEnv.project ++ ") p.stdenv; zlib = p.zlib.dev; }"
  }
  let tools ← IO.ofExcept ((pkgs.get "tools").bind Nixpkgs.StdEnv.fromValue)
  let dev ← IO.ofExcept ((pkgs.get "zlib").bind Nix.Value.asOutput)
  let result ← (Nixpkgs.pigz tools dev).run (Nix.register dir)
  IO.println (result.drv.val.path dir)
```

## Compose package sets

[Compression](Nixpkgs/Compression.lean) is a Lean record of plans and a function. The constructor takes one zlib output and passes it to [pigz](Nixpkgs/Pigz.lean), [libpng](Nixpkgs/Libpng.lean) and [OptiPNG](Nixpkgs/Optipng.lean). OptiPNG also needs libpng. Leaving that argument open lets the caller change libpng after constructing the set.

```text
zlib ──┬──▶ pigz
       ├──▶ libpng ──┐
       └─────────────┴──▶ OptiPNG
```

The scope of a change follows from where you pass a value. Supply a different zlib when constructing the set to change every consumer. Copy one field to change only that package.

```lean
import Nixpkgs
open Nix Nixpkgs

def applications (pkgs : Compression) : Plan (Output × Output) := do
  return (← pkgs.pigz, ← pkgs.optipng)

def defaults (tools : StdEnv) :=
  Compression.withZlib tools applications

def allImportedZlib (tools : StdEnv) (dev : Output) :=
  applications (compression tools dev)

def onlyPigzImportedZlib (tools : StdEnv) (dev : Output) :=
  Compression.withZlib tools fun pkgs =>
    let other := compression tools dev
    applications { pkgs with pigz := other.pigz }
```

Here `dev` is the imported zlib output from the previous example. Both versions can coexist in one plan. Selecting `pkgs.pigz` alone never registers libpng or OptiPNG. Sharing is explicit. Binding a plan once and passing its output shares the result. Running the same plan twice can issue the same registration requests twice.

Lean proves that replacing `pigz` leaves the entire OptiPNG plan equal, and that setting `libpng := pure png` passes that exact output to OptiPNG without requesting another libpng build. These statements concern the wiring of the plans. The caller is responsible for selecting compatible outputs. The actual builds and upstream tests exercise the resulting binaries.

The CLI also accepts `libpng` and `optipng` with the default Lean zlib.

```sh
drv=$(.lake/build/bin/metacompilation optipng --impure --expr '(import <nixpkgs> {}).stdenv')
out=$(nix build --no-link --print-out-paths "$drv^out")
"$out/bin/optipng" -version
```

## Representation and validation

[Path.lean](Nix/Path.lean) separates the [store directory and basename](https://nix.dev/manual/nix/2.35/store/store-path.html). `ValidBase` is a decidable proposition. A `StorePath` carries a basename and evidence of its syntactic validity. Rendering takes a `StoreDir`. A valid basename alone tells us nothing about whether the object exists or can be moved between stores.

[Derivation.lean](Nix/Derivation.lean) models [Nix derivation JSON v4](https://nix.dev/manual/nix/2.35/protocols/json/derivation/) and the [Nix 2.35.6 output rules](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/derivations.cc#L755-L809). The output constructors cover input-addressed, deferred, fixed, floating and impure outputs. A fixed derivation has exactly one output named `out`. Floating outputs share an algorithm. `DrvInput.via` describes a path through the dynamic input tree. Multiple selections of one producer merge during encoding.

1. Construct a `DerivationSpec` with explicit inputs, outputs, attributes and build fields.
2. `spec.check` returns a `Derivation` carrying a proof of `spec.Valid` or an error. `check_iff` proves agreement with this local predicate. It covers structural invariants such as output names, uniqueness and compatible hash methods.
3. [Json.lean](Nix/Json.lean) encodes the checked object. `registrationJson` also fills in missing empty output slots before Nix computes paths.
4. [Store.lean](Nix/Store.lean) provides `checkWithStore` for a dry run and `registerDerivation` to register it. Both use [nix derivation add](https://nix.dev/manual/nix/2.35/command-ref/new-cli/nix3-derivation-add). Store-dependent checks include computed output paths and feature support. Acceptance does not guarantee that the build will succeed.

[Recipe.lean](Nix/Recipe.lean) defines single-output recipes and strings that track dependencies. For example, `nix!"{bash}/bin/bash"` renders a path and records the source input. An interpolated `Output` records its producer and selected output name. Literal text carries no dependencies.

Lean proves that concatenation preserves rendering and inputs, and that recipe dependency collection finds exactly the explicit references in the builder, arguments and environment values. Equivalence to the Nix implementation, JSON encoding and build execution remain unproved.

## Optional Nix tests

Run `lake test -- --eval` to exercise the real evaluator in read-only mode with local expressions and no Nixpkgs dependency.

The store test uses a nondefault store directory and two dry runs. It checks that Nix accepts a multi-output derivation and rejects an inconsistent output binding.

```sh
NIX_STORE_DIR=/opt/alternate/store lake test -- --store /opt/alternate/store
```
