module

public import Nix.Value
public import Nixpkgs.Package

@[expose] public section

namespace Nixpkgs.StdEnv

/-- Select only the fields needed by mkDerivation while Nix still has the
original lazy attribute set. The stdenv itself becomes a named output. -/
def project : String := "stdenv: { inherit stdenv; inherit (stdenv) system shell; }"

def fromValue (value : Nix.Value) : Except String StdEnv := do
  let system ← (← value.get "system").asString
  let shell ← (← value.get "shell").asBuildString
  let stdenv ← (← value.get "stdenv").asOutput
  return { system, shell, stdenv }

end Nixpkgs.StdEnv
