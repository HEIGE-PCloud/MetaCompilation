# A Lean frontend for the Nix store

[GNU Hello](Nixpkgs/Hello.lean) is a Lean package definition. It creates a fixed-output fetch for the source archive and a second derivation that builds and tests the package. Lean generates both recipes without evaluating Nix expressions. The build reuses an existing Bash and Nixpkgs `stdenv`, including its `genericBuild` shell function.

## Two libraries

- [`import Nix`](Nix.lean) provides the eDSL and the store backend. [`Nix.Plan`](Nix/Plan.lean) describes a sequence of recipe requests. Each step receives an `Output` that later recipes can reference.
- [`import Nixpkgs`](Nixpkgs.lean) provides the package set. [Package.lean](Nixpkgs/Package.lean) uses only `Nix.Plan` and its dependencies to define `fetchurl`, `Package`, and `StdEnv.mkDerivation`. The choice of Bash, the `stdenv` setup script, and the build phases belongs here.

[Main.lean](Main.lean) runs the plan returned by `Nixpkgs.hello` with `Nix.register`. [Tests.lean](Tests.lean) runs it with deterministic store responses. Both libraries can be built separately from the repository root.

```sh
lake build Nix
lake build Nixpkgs
lake build
lake test
```

## Build GNU Hello

The tests run without Nix. To register and build the example, use Nix 2.35 with `nix-command` enabled. Set `bashRoot` and `stdenvRoot` to existing store roots for your system. If needed, obtain them once using Nixpkgs with flakes enabled.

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

The CLI infers the logical store directory from the Bash root. The supplied roots and the configured Nix store must share that directory. The CLI checks paths returned by Nix against it. The example was tested on `aarch64-darwin` with Nix 2.35.6. Its hash and Darwin linker flag follow the [Nixpkgs GNU Hello recipe](https://github.com/NixOS/nixpkgs/blob/nixos-25.05/pkgs/by-name/he/hello/package.nix).

## Representation and validation

[Path.lean](Nix/Path.lean) separates the [store directory and basename](https://nix.dev/manual/nix/2.35/store/store-path.html). `ValidBase` is a decidable proposition. A `StorePath` carries a basename and evidence of its syntactic validity. Rendering takes a `StoreDir`. A valid basename alone tells us nothing about whether the object exists or can be moved between stores.

[Derivation.lean](Nix/Derivation.lean) models [Nix derivation JSON v4](https://nix.dev/manual/nix/2.35/protocols/json/derivation/) and the [Nix 2.35.6 output rules](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/derivations.cc#L755-L809). The output constructors cover input-addressed, deferred, fixed, floating and impure outputs. A fixed derivation has exactly one output named `out`. Floating outputs share an algorithm. `DrvInput.via` describes a path through the dynamic input tree. Multiple selections of one producer merge during encoding.

1. Construct a `DerivationSpec` with explicit inputs, outputs, attributes and build fields.
2. `spec.check` returns a `Derivation` carrying a proof of `spec.Valid` or an error. `check_iff` proves agreement with this local predicate. It covers structural invariants such as output names, uniqueness and compatible hash methods.
3. [Json.lean](Nix/Json.lean) encodes the checked object. `registrationJson` also fills in missing empty output slots before Nix computes paths.
4. [Store.lean](Nix/Store.lean) provides `checkWithStore` for a dry run and `registerDerivation` to register it. Both use [nix derivation add](https://nix.dev/manual/nix/2.35/command-ref/new-cli/nix3-derivation-add). Store-dependent checks include computed output paths and feature support. Acceptance does not guarantee that the build will succeed.

[Recipe.lean](Nix/Recipe.lean) defines single-output recipes and strings that track dependencies. For example, `nix!"{t.bash}/bin/bash"` renders a path and records the source input. An interpolated `Output` records its producer and selected output name. Literal text carries no dependencies.

Lean proves that concatenation preserves rendering and inputs, and that recipe dependency collection finds exactly the explicit references in the builder, arguments and environment values. Equivalence to the Nix implementation, JSON encoding and build execution remain unproved.

## Optional Nix conformance test

This uses a nondefault store directory and two dry runs. It checks that Nix accepts a multi-output derivation and rejects an inconsistent output binding.

```sh
NIX_STORE_DIR=/opt/alternate/store lake test -- --store /opt/alternate/store
```
