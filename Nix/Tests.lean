module

import all Init.Data.List.SplitOn.Basic
import Nix
import Nix.Examples.Hello

open Nix Lean

example : ValidBase "00000000000000000000000000000000-bash" := by decide
example : ¬ ValidName "..-invalid" := by decide
example : CanonicalDir "/opt/alternate/store" := by decide

private def path (name : String) : IO StorePath :=
  IO.ofExcept (StorePath.ofBase ("00000000000000000000000000000000-" ++ name))

private def check (condition : Bool) (msg : String) : IO Unit :=
  unless condition do throw (IO.userError msg)

private def checkJson (dir : StoreDir) (job : Recipe) (expected : Json) : IO Unit := do
  let actual := (← IO.ofExcept (job.lower dir)).registrationJson
  check (actual == expected) s!"{job.name} mismatch\nexpected {expected}\ngot {actual}"

/-- Interpolation, repeated inputs, a literal lookalike path, and all three field types. -/
private def testLowering (dir : StoreDir) : IO Unit := do
  let bash ← path "bash"
  let config ← path "config"
  let dep : Output := { drv := ← IO.ofExcept (← path "lib.drv").asDrv, out := ← path "lib" }
  let literal ← path "literal"
  let job : Recipe := {
    name := "consumer"
    system := "aarch64-darwin"
    builder := nix!"{bash}/bin/bash"
    args := [nix!"-I{dep}/include", nix!"-L{dep}/lib", literal.path dir]
    env := [("CONFIG", nix!"{config}/file")]
  }
  let drvs := Json.mkObj [(dep.drv.val.base, json% {"outputs": ["out"], "dynamicOutputs": {}})]
  checkJson dir job (json% {
    "version": 4, "name": "consumer", "system": "aarch64-darwin",
    "builder": $(bash.path dir ++ "/bin/bash"),
    "args": $([s!"-I{dep.out.path dir}/include", s!"-L{dep.out.path dir}/lib", literal.path dir]),
    "env": {"CONFIG": $(config.path dir ++ "/file"), "out": ""},
    "inputs": {"srcs": [$(bash.base), $(config.base)], "drvs": $drvs},
    "outputs": {"out": {}}
  })
  let invalidEnvs : List (List (String × BuildString)) :=
    [[("x", "a"), ("x", "b")], [("out", "bad")], [("a=b", "bad")]]
  for env in invalidEnvs do
    let bad := { job with env }
    check (!(bad.lower dir).isOk) "invalid environment accepted"
  for invalid in ["", "/tmp/" ++ bash.base, bash.path dir ++ "/bin", dir.withSlash ++ "abc-foo"] do
    check (!(StorePath.parse dir invalid).isOk) s!"invalid store root accepted: {invalid}"

/-- Replay the actual package with deterministic store responses, without launching Nix. -/
private def testHello (dir : StoreDir) : IO Unit := do
  let bash ← path "bash"
  let stdenv ← path "stdenv"
  let tarball : Output := { drv := ← IO.ofExcept (← path "src.drv").asDrv, out := ← path "src" }
  let built : Output := { drv := ← IO.ofExcept (← path "hello.drv").asDrv, out := ← path "hello" }
  let plan := Nix.Examples.hello ⟨"x86_64-linux", bash, stdenv⟩
  let recordJob (d : Recipe) : StateM (List Recipe) Output := do
    modify (d :: ·)
    return if d.builder.render dir == "builtin:fetchurl" then tarball else built
  let (result, [pkg, fetch]) := (plan.run recordJob).run []
    | throw (IO.userError "expected a fetch and a build")
  check (result == built) "wrong final output"
  checkJson dir fetch (json% {
    "version": 4, "name": "hello-2.12.1.tar.gz", "system": "builtin",
    "builder": "builtin:fetchurl", "args": [],
    "env": {"out": "", "url": "https://ftp.gnu.org/gnu/hello/hello-2.12.1.tar.gz"},
    "inputs": {"srcs": [], "drvs": {}},
    "outputs": {"out": {"method": "flat", "hash": "sha256-jZkUKv2SV28wsM18tCqNxoCZmLxdYH2Idh9RLibH2yA="}}
  })
  check (pkg.inputs == [.source bash, .source stdenv, .built tarball]) "wrong package inputs"
  check (pkg.env.all fun (key, _) => key != "NIX_LDFLAGS") "Darwin flags leaked to Linux"

private def testPaths (dir : StoreDir) : IO Unit := do
  let p ← path ".hidden-1"
  let s := p.path dir
  check ((← IO.ofExcept (StoreDir.ofRoot s)) == dir) "wrong store directory"
  check ((← IO.ofExcept (StorePath.parse dir s)) == p) "path round trip"
  check (!p.asDrv.isOk) "non-derivation used as a producer"
  for bad in ["relative", "/a//b", "/a/./b", "/a/../b", "/store/"] do
    check (!(StoreDir.parse bad).isOk) s!"invalid store directory accepted: {bad}"
  for name in ["", ".", "..", ".-x", "..-x", "bad/name", "λ", String.ofList (List.replicate 212 'a')] do
    check (!decide (ValidName name)) s!"invalid store name accepted: {name}"
  check (decide (ValidName (String.ofList (List.replicate 211 'x')))) "name length boundary"
  check (!decide (ValidBase "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee-invalid")) "invalid Nix32"
  check (!decide (ValidDigest .sha256 "abc=")) "short digest"

private def testSpec : IO Unit := do
  let drv ← IO.ofExcept (← path "producer.drv").asDrv
  let spec : DerivationSpec := {
    name := "consumer", system := "example", builder := "builder"
    outputs := .deferred ["bin", "dev"]
    structuredAttrs := some [("debug", .bool true)]
    drvs := [
      {drv, outputs := ["out"]}, {drv, outputs := ["dev", "out"]},
      {drv, via := ["nested", "pkg"], outputs := ["lib"]}
    ]
  }
  let checked ← IO.ofExcept spec.check
  let result := checked.registrationJson
  check ((← IO.ofExcept (checked.toJson.getObjVal? "env")) == json% {}) "encoding changed env"
  let expected := json% {
    "outputs": ["out", "dev"], "dynamicOutputs": {
      "nested": {"outputs": [], "dynamicOutputs": {
        "pkg": {"outputs": ["lib"], "dynamicOutputs": {}}
      }}
    }
  }
  let dep ← IO.ofExcept do
    let inputs ← result.getObjVal? "inputs"
    let drvs ← inputs.getObjVal? "drvs"
    drvs.getObjVal? drv.val.base
  check (dep == expected) "nested or repeated producer dependency lost"
  check ((← IO.ofExcept (result.getObjVal? "env")) == json% {"bin": "", "dev": ""}) "output slots"
  check ((← IO.ofExcept (result.getObjVal? "structuredAttrs")) == json% {"debug": true}) "attributes"
  for bad in [Outputs.deferred [], .input [], .deferred ["a", "a"], .floating .sha1 [], .impure []] do
    check (!({spec with outputs := bad}).check.isOk) "empty or duplicate outputs accepted"
  check (!({spec with name := "bad/name"}).check.isOk) "invalid derivation name accepted"
  check (!({spec with env := [("__json", "{}")]}).check.isOk) "reserved binding accepted"
  let sha1 : Nix.Hash := ⟨.sha1, "AAAAAAAAAAAAAAAAAAAAAAAAAAA=", by decide⟩
  check (!({spec with outputs := .fixed .text sha1}).check.isOk) "invalid text hash accepted"
  let p ← path "consumer"
  check ((Outputs.input [("out", p)]).toJson == json% {"out": {"path": $(p.base)}}) "input path"
  check ((Outputs.floating .sha256 [("x", .nar)]).toJson ==
    json% {"x": {"method": "nar", "hashAlgo": "sha256"}}) "floating output"
  check ((Outputs.impure [("x", .flat, .sha1)]).toJson ==
    json% {"x": {"method": "flat", "hashAlgo": "sha1", "impure": true}}) "impure output"

/- Optional conformance test. Both calls are dry runs. The second recipe has
   locally legal fields but claims a path inconsistent with the computed hash. -/
private def testStore (dir : StoreDir) : IO Unit := do
  let spec : DerivationSpec := {
    name := "multi", system := "test", builder := "builder"
    outputs := .deferred ["bin", "dev"]
  }
  let drv ← checkWithStore dir (← IO.ofExcept spec.check)
  check (drv.val.base.endsWith "-multi.drv") "unexpected multi-output derivation path"
  let wrong := (← path "multi-bin").path dir
  let bad ← IO.ofExcept ({spec with env := [("bin", wrong)]}).check
  let rejected ← try
    let _ ← checkWithStore dir bad
    pure false
  catch e =>
    pure (e.toString.contains "incorrect environment variable")
  check rejected "expected Nix to reject the conflicting output path"

public def main (args : List String) : IO Unit := do
  for root in ["/opt/alternate/store", "/nix/store", "/"] do
    let dir ← IO.ofExcept (StoreDir.parse root)
    testPaths dir
    testLowering dir
    testHello dir
  testSpec
  match args with
  | [] => pure ()
  | ["--store", root] => testStore (← IO.ofExcept (StoreDir.parse root))
  | _ => throw (IO.userError "usage: lake test [-- --store DIRECTORY]")
  IO.println "Nix path, derivation and recipe tests passed"
