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

/-- The recipe interpreter needs a single statically known output named 'out'. -/
def register (dir : StoreDir) (job : Recipe) : IO Output := do
  let drv ← registerDerivation dir (← IO.ofExcept (job.lower dir))
  let path ← IO.Process.run {cmd := "nix-store", args := #["--query", "--outputs", drv.val.path dir]}
  let out ← IO.ofExcept (StorePath.parse dir path.trimAscii.toString)
  return { drv, out }

end Nix
