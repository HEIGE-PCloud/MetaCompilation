module

public import Nix.Derivation
public import Nix.Unique

@[expose] public section

namespace Nix
open Lean

def Outputs.toJson : Outputs → Json
  | .input ps => Json.mkObj <| ps.map fun (k, p) => (k, json% {"path": $(p.base)})
  | .deferred ns => Json.mkObj <| ns.map fun k => (k, json% {})
  | .fixed m h => json% {"out": {"method": $(m.name), "hash": $(h.sri)}}
  | .floating alg ms => Json.mkObj <| ms.map fun (k, m) =>
      (k, json% {"method": $(m.name), "hashAlgo": $(alg.name)})
  | .impure specs => Json.mkObj <| specs.map fun (k, m, alg) =>
      (k, json% {"method": $(m.name), "hashAlgo": $(alg.name), "impure": true})

/-- Merge uses of a producer instead of letting later references overwrite earlier ones. -/
inductive InputTree where
  | node (outputs : List String) (children : List (String × InputTree))

namespace InputTree

def empty : InputTree := .node [] []

def insert (via : List String) (names : List String) (tree : InputTree) : InputTree :=
  let .node outputs children := tree
  match via with
  | [] => .node (firstUses (outputs ++ names)) children
  | name :: rest =>
    let child := (children.lookup name).getD empty
    .node outputs ((name, insert rest names child) :: children.filter (·.1 != name))

def toJson : InputTree → Json
  | .node outputs children =>
    let dynamic := Json.mkObj (children.map fun c => (c.1, c.2.toJson))
    json% {"outputs": $outputs, "dynamicOutputs": $dynamic}
termination_by tree => sizeOf tree
decreasing_by
  rename_i hc
  have h := List.sizeOf_lt_of_mem hc
  cases c
  simp_all
  omega

end InputTree

def inputDrvsJson (deps : List DrvInput) : Json :=
  -- Raw specs can still repeat a producer or select dynamic outputs.
  -- Index the roots so each producer updates only its own subtree.
  let roots := deps.foldl (fun (acc : Std.HashMap String InputTree) dep =>
    let key := dep.drv.val.base
    acc.insert key ((acc.getD key .empty).insert dep.via dep.outputs)) {}
  Json.mkObj (roots.toList.map fun (k, t) => (k, t.toJson))

/-- Encode a checked store derivation exactly as specified. -/
def Derivation.toJson (d : Derivation) : Json :=
  let env := Json.mkObj (d.env.map fun (k, v) => (k, .str v))
  let result := json% {
    "version": 4, "name": $(d.name), "system": $(d.system),
    "builder": $(d.builder), "args": $(d.args), "env": $env,
    "inputs": {"srcs": $((firstUses d.srcs).map StorePath.base), "drvs": $(inputDrvsJson d.drvs)},
    "outputs": $(d.outputs.toJson)
  }
  match d.structuredAttrs with
    | none => result
    | some attrs => result.setObjVal! "structuredAttrs" (Json.mkObj attrs)

/-- For registration, supply masked output slots before Nix computes paths.
Preserve any explicit bindings so Nix can check them. -/
def Derivation.registrationJson (d : Derivation) : Json :=
  match d.outputs with
  | .deferred _ | .fixed .. =>
    let env := Json.mkObj ((d.outputs.names.map fun k => (k, .str "")) ++
      d.env.map fun (k, v) => (k, .str v))
    d.toJson.setObjVal! "env" env
  | _ => d.toJson

end Nix
