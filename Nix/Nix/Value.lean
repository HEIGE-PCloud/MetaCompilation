module

public import Nix.Recipe

@[expose] public section

namespace Nix
open Lean

/-- Finite results of Nix evaluation. Derivations are leaves, so their passthru
attributes (including functions and cycles) need never be forced. -/
inductive Value where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | float (n : JsonNumber)
  | string (s : BuildString)
  | path (p : StorePath)
  | output (o : Output)
  | list (items : List Value)
  | attrs (fields : List (String × Value))
  deriving Repr

namespace Value

def get (v : Value) (key : String) : Except String Value := do
  let .attrs fields := v | throw s!"expected an attribute set when selecting '{key}'"
  let some value := fields.lookup key | throw s!"missing Nix attribute '{key}'"
  return value

def asOutput : Value → Except String Output
  | .output o => .ok o
  | _ => .error "expected a Nix derivation"

def asBuildString : Value → Except String BuildString
  | .string s => .ok s
  | .output o => .ok (o : BuildString)
  | .path p => .ok (p : BuildString)
  | _ => .error "expected a Nix string, path or derivation"

/-- Disallow accidentally discarding the dependencies of a contextual string. -/
def asString : Value → Except String String
  | .string ⟨[.text s]⟩ => .ok s
  | _ => .error "expected a context-free Nix string"

/-- String context is independent of the rendered text, even after substring. -/
def importString (dir : StoreDir) (text : String) (ctx : Json) : Except String BuildString := do
  let mut refs := #[]
  for (key, info) in (← ctx.getObj?).toList do
    let p ← StorePath.parse dir key
    for (kind, value) in (← info.getObj?).toList do
      match kind, value with
      | "path", .bool true => refs := refs.push (.context (.source p))
      | "outputs", .arr names =>
        let drv ← p.asDrv
        for name in names do
          refs := refs.push (.context (.built drv (← name.getStr?)))
      | "allOutputs", .bool true => refs := refs.push (.context (.deep (← p.asDrv)))
      | _, _ => throw s!"invalid Nix string context '{kind}'"
  return ⟨.text text :: refs.toList⟩

/-- Decode the tagged result of the CLI projection. Attribute names travel
separately because Nix JSON gives an attribute named 'outPath' special meaning. -/
def decode (dir : StoreDir) : Json → Except String Value
  | .arr xs => do
    match _h : xs.toList with
    | [.str "null"] => return .null
    | [.str "bool", .bool b] => return .bool b
    | [.str "int", i] => return .int (← i.getInt?)
    | [.str "float", .num n] => return .float n
    | [.str "string", .str text, ctx] => return .string (← importString dir text ctx)
    | [.str "path", .str p] => return .path (← StorePath.parse dir p)
    | [.str "derivation", .str drv, .str name, .str outPath] =>
      let drv ← (← StorePath.parse dir drv).asDrv
      return .output { drv, name, out := ← StorePath.parse dir outPath }
    | .str "list" :: items => return .list (← items.mapM (fun x => decode dir x))
    | .str "set" :: keys :: items =>
      let names : List String ← fromJson? keys
      unless names.length == items.length do throw "invalid Nix attribute set"
      return .attrs (names.zip (← items.mapM (fun x => decode dir x)))
    | _ => throw "invalid tagged Nix value"
  | _ => .error "expected a tagged Nix value"
termination_by j => sizeOf j
decreasing_by
  all_goals
    rename_i hx
    apply Nat.lt_trans (Array.sizeOf_lt_of_mem (a := x) (as := xs) ?_)
    · simp
    · rw [← Array.mem_toList_iff, _h]
      simp [hx]

end Value
end Nix
