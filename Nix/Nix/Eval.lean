module

public import Nix.Value

namespace Nix

/-- Apply a Nix function before forcing the selected result. Pure evaluation is
the default. Read-only evaluation is useful for inspecting unregistered plans. -/
public structure EvalOptions where
  apply : String := "x: x"
  impure : Bool := false
  readOnly : Bool := false

-- Keep the source expression separate from the projection. In particular, do
-- not force stdenv's entire attribute set or stringify its derivation to a path.
private def encoder := r#"
project: root:
let
  encode = value:
    let t = builtins.typeOf value; in
    if t == "null" then [ t ]
    else if t == "string" then [ t value (builtins.getContext value) ]
    else if t == "path" then [ t "${value}" ]
    else if t == "list" then [ t ] ++ map encode value
    else if t == "set" then
      if (value.type or null) == "derivation" && value ? drvPath && value ? outPath
      then [ "derivation" value.drvPath value.outputName value.outPath ]
      else let keys = builtins.attrNames value;
           in [ t keys ] ++ map (k: encode value.${k}) keys
    else if t == "lambda" then throw "apply the Nix function before importing its result"
    else if builtins.elem t [ "bool" "int" "float" ] then [ t value ]
    else throw "unsupported Nix value: ${t}";
in { storeDir = builtins.storeDir; value = encode (project root); }
"#

/-- Evaluate trusted Nix source through the CLI and lift the result into Lean.
The returned store directory also governs any contextual strings in the value. -/
public def eval (expr : String) (opts : EvalOptions := {}) : IO (StoreDir × Value) := do
  let mut args := #["eval", "--json", "--expr", expr, "--apply", "(" ++ encoder ++ ") (" ++ opts.apply ++ "\n)"]
  if opts.impure then args := args.push "--impure"
  if opts.readOnly then args := args.push "--read-only"
  let stdout ← IO.Process.run {cmd := "nix", args}
  IO.ofExcept do
    let result ← Lean.Json.parse stdout
    let dir ← StoreDir.parse (← (← result.getObjVal? "storeDir").getStr?)
    return (dir, ← Value.decode dir (← result.getObjVal? "value"))

end Nix
