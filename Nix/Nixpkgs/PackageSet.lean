module

public import Std.Data.HashMap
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

/-- Standalone selections can still be compiled and registered individually. -/
public structure Selection (α : Type) where
  private mk ::
  dir : StoreDir
  private compile : Unit → Except String (Plan α)

public def Selection.plan (s : Selection α) := s.compile ()

public def Selection.register (s : Selection α) : IO α := do
  (← IO.ofExcept s.plan).run (Nix.register s.dir)

/-- A configured collection. Accessors select packages on demand. -/
public structure PackageSet where
  private mk ::
  dir : StoreDir
  tools : StdEnv
  private graph : Graph

private abbrev Cache := Std.HashMap String Output

/-- A computation scoped to one immutable package set. A later request can
depend on any earlier result. The index prevents mixing configurations. -/
public structure Request (pkgs : PackageSet) (α : Type) where
  private mk ::
  private build : StateT (Std.HashMap String Output) (ExceptT String Plan) α

@[no_expose] public instance {p : PackageSet} : Monad (Request p) where
  pure a := ⟨pure a⟩
  bind a f := ⟨a.build >>= fun x => (f x).build⟩

/-- A package selection has both a standalone plan and a deferred request.
Lean lifts it into the surrounding registration block at each bind. -/
public structure PackageSelection (p : PackageSet) (α : Type) extends Selection α where
  private mk ::
  private request : Request p α

public instance {p : PackageSet} {α : Type} : CoeOut (PackageSelection p α) (Selection α) :=
  ⟨PackageSelection.toSelection⟩

@[no_expose] public instance {p : PackageSet} : MonadLift (PackageSelection p) (Request p) where
  monadLift s := s.request

namespace PackageSet

/-- Compile the block to a pure plan. A later request may fail to resolve
after the store has supplied outputs to the earlier continuation. -/
public def plan (p : PackageSet) (body : Request p α) : Plan (Except String α) :=
  (body.build.run' {}).run

/-- Register the requested packages, sharing each dependency within this run. -/
public def register (p : PackageSet) (body : Request p α) : IO α := do
  IO.ofExcept (← (p.plan body).run (Nix.register p.dir))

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

/-- A previously computed output cuts off traversal at that node. Keep all
slots from the new schedule, including indirect dependencies. -/
private def selection (p : PackageSet) (names : List String)
    (pick : (program : Graph.Program) → Except String (Vector Output program.size → α)) :
    PackageSelection p α :=
  let compile (graph : Graph) := (graph.schedule names).mapError toString
  let standalone : Selection α := ⟨p.dir, fun _ => do
    let program ← compile p.graph
    let project ← pick program
    return program.schedule.emit fun vs => pure (project vs)⟩
  let request : Request p α := ⟨do
    let cache ← getThe Cache
    let graph : Graph := fun name =>
      match cache[name]? with
      | some out => some (.imported out)
      | none => p.graph name
    let program ← ofExcept (compile graph)
    let project ← ofExcept (pick program)
    let values ← liftM (program.schedule.emit pure)
    modifyThe Cache fun outputs => program.schedule.foldOutputs values outputs Std.HashMap.insert
    return project values⟩
  ⟨standalone, request⟩

/-- Resolve all targets before running the first recipe of this selection. -/
public def select (p : PackageSet) (targets : List Target) : PackageSelection p (List Output) :=
  selection p (targets.map Target.name) fun program =>
    pure fun vs => program.targets.map vs.get

public def get (p : PackageSet) (target : Target) : PackageSelection p Output :=
  selection p [target.name] fun program => do
    let [i] := program.targets | throw "expected one package result"
    return fun vs => vs.get i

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
