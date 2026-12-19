module

public import Nix.Eval
public import Nix.Store
public import Nixpkgs.Interop
public import Nixpkgs.Hello
public import Nixpkgs.Compression
public import Nixpkgs.Graph

open Nix
namespace Nixpkgs

/-- A selector is independent of the environment that will supply the package.
Libraries can add selectors in this namespace without extending an enum. -/
public structure Target where
  name : String
  deriving Repr, DecidableEq

namespace Target
@[expose, match_pattern] public def hello : Target := ⟨"hello"⟩
@[expose, match_pattern] public def zlib : Target := ⟨"zlib"⟩
@[expose, match_pattern] public def pigz : Target := ⟨"pigz"⟩
@[expose, match_pattern] public def libpng : Target := ⟨"libpng"⟩
@[expose, match_pattern] public def optipng : Target := ⟨"optipng"⟩
end Target

/-- After the build environment, a recipe takes one output per dependency. -/
@[expose] public def Builder : Nat → Type
  | 0 => Plan Output
  | n + 1 => Output → Builder n

private def applyBuilder : (n : Nat) → Builder n → (Fin n → Output) → Plan Output
  | 0, make, _ => make
  | n + 1, make, args => applyBuilder n (make (args 0)) (fun i => args i.succ)

private def recipe (tools : StdEnv) (deps : List Target)
    (make : StdEnv → Builder deps.length) : Node where
  deps := deps.map Target.name
  build args := applyBuilder deps.length (make tools) (fun i => args (Fin.cast (by simp) i))

/-- The default collection uses the same recipe interface as user packages. -/
public def packages (tools : StdEnv) : Graph := fun key =>
  match (⟨key⟩ : Target) with
  | .hello => some (recipe tools [] hello)
  | .zlib => some (recipe tools [] zlib)
  | .pigz => some (recipe tools [.zlib] pigz)
  | .libpng => some (recipe tools [.zlib] libpng)
  | .optipng => some (recipe tools [.zlib, .libpng] optipng)
  | _ => none

/-- Selecting packages is pure. Registration is a separate IO operation. -/
public structure Selection (α : Type) where
  private mk ::
  dir : StoreDir
  plan : Except String (Plan α)

public def Selection.register (s : Selection α) : IO α := do
  (← IO.ofExcept s.plan).run (Nix.register s.dir)

/-- A configured collection. Accessors select packages on demand. -/
public structure PackageSet where
  private mk ::
  dir : StoreDir
  tools : StdEnv
  private graph : Graph

namespace PackageSet

public def ofStdEnv (dir : StoreDir) (tools : StdEnv) : PackageSet :=
  ⟨dir, tools, packages tools⟩

/-- Install a pre-existing output in place of a package, including for
transitive consumers. An imported output needs no registration. -/
public def withOutput (p : PackageSet) (target : Target) (out : Output) : PackageSet :=
  { p with graph := p.graph.insert target.name (.imported out) }

/-- Add or replace a package. Pass dependencies in recipe argument order.
They are resolved in the final package set, including any later overrides. -/
public def withPackage (p : PackageSet) (target : Target)
    (deps : List Target) (make : StdEnv → Builder deps.length) : PackageSet :=
  { p with graph := p.graph.insert target.name (recipe p.tools deps make) }

/-- Select all targets in one compilation to share common dependencies. -/
public def select (p : PackageSet) (targets : List Target) : Selection (List Output) :=
  ⟨p.dir, (p.graph.compile (targets.map Target.name)).mapError toString⟩

/-- Select a single package without making callers unpack a singleton list. -/
public def get (p : PackageSet) (target : Target) : Selection Output :=
  ⟨p.dir, do
    let program ← (p.graph.schedule [target.name]).mapError toString
    let [i] := program.targets | throw "expected one package result"
    return program.schedule.emit fun vs => pure (vs.get i)⟩

public def hello (p : PackageSet) := p.get .hello
public def zlib (p : PackageSet) := p.get .zlib
public def pigz (p : PackageSet) := p.get .pigz
public def libpng (p : PackageSet) := p.get .libpng
public def optipng (p : PackageSet) := p.get .optipng

end PackageSet

/-- Load the store directory and build tools from a trusted stdenv expression. -/
public def fromExpr (expr : String) (impure := false) : IO PackageSet := do
  let (dir, value) ← Nix.eval expr {impure, apply := StdEnv.project}
  return .ofStdEnv dir (← IO.ofExcept (StdEnv.fromValue value))

end Nixpkgs
