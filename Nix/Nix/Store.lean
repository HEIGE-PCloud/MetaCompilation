module

public import Nix.Json
public import Nix.Recipe

public section

namespace Nix

private def submit (dir : StoreDir) (d : Derivation) (dryRun : Bool) : IO DrvPath := do
  let args := #["derivation", "add"] ++ (if dryRun then #["--dry-run"] else #[])
  let path ← IO.Process.run {cmd := "nix", args} d.registrationJson.compress
  IO.ofExcept do
    let root ← StorePath.parse dir path.trimAscii.toString
    root.asDrv

/-- Ask Nix to validate the derivation in the configured store without registering it. -/
def checkWithStore (dir : StoreDir) (d : Derivation) : IO DrvPath :=
  submit dir d true

/-- Validate and register, including derivations with no statically known output paths. -/
def registerDerivation (dir : StoreDir) (d : Derivation) : IO DrvPath :=
  submit dir d false

/-- Query by binding so multiple output paths cannot be confused by order. -/
def register (dir : StoreDir) (job : Recipe) : IO Output := do
  let drv ← registerDerivation dir (← IO.ofExcept (job.lower dir))
  let resolve (key : String) : IO StorePath := do
    let path ← IO.Process.run {
      cmd := "nix-store", args := #["--query", "--binding", key, drv.val.path dir]
    }
    IO.ofExcept (StorePath.parse dir path.trimAscii.toString)
  let out ← resolve "out"
  let siblings ← job.extraOutputs.mapM fun k => do return (k, ← resolve k)
  return { drv, out, siblings }

end Nix
