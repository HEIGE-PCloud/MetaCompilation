module

public import SyntheticModel
public import BenchSupport

open Nix
namespace Synth
public section

structure Stats where
  backend : ReadOnly.State := {}
  previous : Std.HashMap String (Recipe × Output) := {}
  computed : Nat := 0

abbrev Run := Case → List StorePath → (Recipe → StateT Stats IO Output) →
  StateT Stats IO (List Output × Nat)

-- A benchmark-local experiment. Reuse a result only for an equal concrete
-- recipe, including all resolved inputs, in the same store and process.
private def evaluate (run : Run) (c : Case) (cache : Bool) (initial : Stats) : IO (String × Stats) := do
  let ctx : ReadOnly.Context := ⟨← IO.ofExcept (StoreDir.parse c.store), BenchSupport.sha256⟩
  let mut files := #[]
  if c.kind == "sources" then
    for i in [:c.n] do
      let name := key i
      let data ← IO.FS.readBinFile (System.FilePath.mk c.files / name)
      files := files.push (← IO.ofExcept (ReadOnly.filePath ctx name data false))
  let handle (job : Recipe) : StateT Stats IO Output := do
    if cache then
      if let some (old, value) := (← get).previous[job.name]? then
        if old == job then return value
    let s ← getThe Stats
    let ((out, _), backend) ← IO.ofExcept ((ReadOnly.compute ctx job).run s.backend)
    let previous := if cache then s.previous.insert job.name (job,out) else s.previous
    set ({backend, previous, computed := s.computed + 1} : Stats)
    return out
  let ((roots, count), stats) ← (run c files.toList handle).run initial
  unless cache || stats.computed == count do throw (IO.userError "wrong schedule size")
  return (String.intercalate "," (roots.map (·.drv.val.path ctx.dir)), stats)

def bench (run : Run) (args : List String) : IO Unit := do
  let [raw, mode] := args | throw (IO.userError "expected workload JSON and mode")
  let c : Case ← IO.ofExcept ((Lean.Json.parse raw).bind Lean.fromJson?)
  if mode == "profile" then
    -- A separate diagnostic pass. Ordinary timings pay no per-job timer cost.
    let backend ← IO.mkRef (0 : Nat)
    let timed : Run := fun input files handle => run input files fun job => do
      let start ← IO.monoNanosNow
      let out ← handle job
      let elapsed := (← IO.monoNanosNow) - start
      backend.modify (· + elapsed)
      return out
    let start ← IO.monoNanosNow
    let (result, stats) ← evaluate timed c false {}
    let elapsed := (← IO.monoNanosNow) - start
    IO.println s!"{elapsed} {← backend.get} {stats.computed}"
    IO.println result
  else if mode == "incremental" then
    let (before, base) ← evaluate run {c with edit := "none"} true {}
    let start ← IO.monoNanosNow
    let (result, stats) ← evaluate run c true {base with computed := 0}
    IO.println s!"{(← IO.monoNanosNow) - start} {stats.computed}"
    IO.println before
    IO.println result
  else
    let some count := mode.toNat? | throw (IO.userError "expected batch size, profile or incremental")
    for i in [:count] do
      let (result, _) ← evaluate run {c with seed := c.seed + i} false {}
      IO.println result

end
end Synth
