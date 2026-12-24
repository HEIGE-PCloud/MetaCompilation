module

import all Init.Data.List.SplitOn.Basic
import MLIR.Tests
import Nix
import Nixpkgs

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
  let plan := Nixpkgs.hello (.ofPaths "x86_64-linux" bash stdenv)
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
  check (pkg.inputs == [.source bash, .source stdenv, .built tarball.drv tarball.name]) "wrong package inputs"
  check (pkg.env.all fun (key, _) => key != "NIX_LDFLAGS") "Darwin flags leaked to Linux"
  check (pkg.env.all fun (key, _) => key != "buildInputs" && key != "nativeBuildInputs")
    "empty dependency lists changed the recipe"

private def testComposition (dir : StoreDir) : IO Unit := do
  let tools := Nixpkgs.StdEnv.ofPaths "x86_64-linux" (← path "bash") (← path "stdenv")
  let output (name : String) : IO Output := do
    return { drv := ← IO.ofExcept (← path (name ++ ".drv")).asDrv, out := ← path name }
  let recordJob (job : Recipe) : StateT (List Recipe) IO Output := do
    modify (job :: ·)
    output job.name
  let plan := Nixpkgs.Compression.withZlib tools (·.pigz)
  let (result, [app, appSrc, lib, libSrc]) ← (plan.run recordJob).run []
    | throw (IO.userError "expected two fetches and two package builds")
  let zlib ← output lib.name
  let spec ← IO.ofExcept (app.lower dir)
  check (result == (← output app.name)) "wrong final package"
  check (spec.env.lookup "buildInputs" == some (zlib.out.path dir)) "missing zlib path"
  check (spec.drvs.map (·.drv) == [(← output appSrc.name).drv, zlib.drv])
    "pigz should depend directly on its source and zlib"
  check (lib.inputs.contains (.built (← output libSrc.name).drv "out")) "missing zlib source"

  -- Supply split outputs from the same producer and a separate build tool.
  let dev := { zlib with name := "dev", out := ← path "zlib-dev" }
  let tool ← output "pkg-config"
  let consumer := tools.mkDerivation {
    pname := "consumer", version := "1", src := ← output appSrc.name
    nativeBuildInputs := [tool], buildInputs := [dev, zlib]
  }
  let (_, [job]) ← (consumer.run recordJob).run []
    | throw (IO.userError "expected just the consumer")
  let lowered ← IO.ofExcept (job.lower dir)
  check (lowered.env.lookup "nativeBuildInputs" == some (tool.out.path dir)) "wrong tool"
  check (lowered.env.lookup "buildInputs" == some s!"{dev.out.path dir} {zlib.out.path dir}")
    "wrong library order or spacing"
  check (job.inputs.contains (.built tool.drv "out")) "missing native input"
  let producer ← IO.ofExcept ((inputDrvsJson lowered.drvs).getObjVal? zlib.drv.val.base)
  check (producer == json% {"outputs": ["dev", "out"], "dynamicOutputs": {}})
    "dropped a selected output"

  -- Select both applications in a single scope. A single zlib fetch and
  -- build serves pigz, libpng and OptiPNG.
  let both (pkgs : Nixpkgs.Compression) : Plan (Output × Output) := do
    return (← pkgs.pigz, ← pkgs.optipng)
  let (_, [opt, _, png, _, pig, _, shared, _]) ←
      ((Nixpkgs.Compression.withZlib tools both).run recordJob).run []
    | throw (IO.userError "expected one shared zlib and three consumers")
  let buildInputs (job : Recipe) : IO (List Input) := do
    let some value := job.env.lookup "buildInputs" | throw (IO.userError "missing buildInputs")
    return value.inputs
  let z := Input.built zlib.drv "out"
  let p := Input.built (← output png.name).drv "out"
  check (shared.name == lib.name && pig.name == app.name) "changed default packages"
  check ((← buildInputs pig) == [z]) "pigz lost shared zlib"
  check ((← buildInputs png) == [z]) "libpng lost shared zlib"
  check ((← buildInputs opt) == [p, z]) "OptiPNG lost libpng or zlib"

  -- Imported outputs are already registered. Replace zlib throughout one
  -- set, then borrow only its pigz plan for the other set.
  let imported := Nixpkgs.compression tools dev
  let localPkgs := Nixpkgs.compression tools zlib
  let mixed := { localPkgs with pigz := imported.pigz }
  let d := Input.built dev.drv "dev"
  for (pkgs, pngZlib) in [(imported, d), (mixed, z)] do
    let (_, [opt', _, png', _, pig', _]) ← ((both pkgs).run recordJob).run []
      | throw (IO.userError "already supplied zlib was requested again")
    check ((← buildInputs pig') == [d]) "pigz lost the imported dev output"
    check ((← buildInputs png') == [pngZlib]) "wrong zlib scope for libpng"
    check ((← buildInputs opt') == [p, pngZlib]) "wrong zlib scope for OptiPNG"

private def recordRegistration (dir : StoreDir) (r : Recipe) : StateT (List Json) IO Output := do
  let d ← IO.ofExcept (r.lower dir)
  modify (d.registrationJson :: ·)
  return { drv := ← IO.ofExcept (← path (r.name ++ ".drv")).asDrv, out := ← path r.name }

private def testPackageSet (dir : StoreDir) : IO Unit := do
  let tools := Nixpkgs.StdEnv.ofPaths "x86_64-linux" (← path "bash") (← path "stdenv")
  let pkgs := Nixpkgs.PackageSet.ofStdEnv dir tools
  let dev : Output := {
    drv := ← IO.ofExcept (← path "import.drv").asDrv, name := "dev", out := ← path "import-dev"
  }
  let compare {α : Type} [BEq α] (selection : Nixpkgs.Selection α) (expected : Plan α) := do
    check (selection.dir == dir) "selection lost its store directory"
    let plan ← IO.ofExcept selection.plan
    let actual ← (plan.run (recordRegistration dir)).run []
    let reference ← (expected.run (recordRegistration dir)).run []
    check (actual == reference) "package selection differs from explicit plan"

  compare pkgs.hello (Nixpkgs.hello tools)
  compare pkgs.pigz (Nixpkgs.Compression.withZlib tools (·.pigz))
  compare (pkgs.select []) (pure ([] : List Output))
  compare (pkgs.select [.pigz, .optipng, .pigz]) do
    Nixpkgs.Compression.withZlib tools fun c => do
      let pig ← c.pigz
      return [pig, ← c.optipng, pig]

  let imported := pkgs.withOutput .zlib dev
  compare imported.zlib (pure dev)
  compare imported.optipng (Nixpkgs.compression tools dev).optipng
  let mixed := pkgs.withPackage .pigz [] fun env => Nixpkgs.pigz env dev
  compare mixed.pigz (Nixpkgs.pigz tools dev)
  compare mixed.optipng (Nixpkgs.Compression.withZlib tools (·.optipng))

  -- A user-defined package picks up subsequent overrides and shares inputs.
  let custom : Nixpkgs.Target := ⟨"my-png"⟩
  let extended := pkgs.withPackage custom [.zlib, .libpng] Nixpkgs.optipng
  compare ((extended.withOutput .zlib dev).select [.libpng, custom]) do
    let png ← Nixpkgs.libpng tools dev
    return [png, ← Nixpkgs.optipng tools dev png]
  check (!(pkgs.get custom).plan.isOk) "extension leaked into original set"
  let cycle := pkgs.withPackage .zlib [.pigz] (fun _ => pure)
  check (!cycle.pigz.plan.isOk) "accepted dependency cycle through a package override"
  compare cycle.hello (Nixpkgs.hello tools)

private def applications (pkgs : Nixpkgs.PackageSet) : Nixpkgs.Request pkgs (Output × Output) := do
  return (← pkgs.pigz, ← pkgs.optipng)

private def testRequests (dir : StoreDir) : IO Unit := do
  let tools := Nixpkgs.StdEnv.ofPaths "x86_64-linux" (← path "bash") (← path "stdenv")
  let pkgs := Nixpkgs.PackageSet.ofStdEnv dir tools
  let run {α : Type} (plan : Plan α) := (plan.run (recordRegistration dir)).run []

  -- The first two packages come from a helper. Reuse both a root and its
  -- transitive input, then mix a batch with the individual requests.
  let block := pkgs.plan do
    let (pig, opt) ← applications pkgs
    let z ← pkgs.zlib
    let again ← pkgs.pigz
    let batch ← pkgs.select [.libpng, .optipng, .zlib]
    return [pig, opt, z, again] ++ batch
  let batch ← IO.ofExcept ((pkgs.select
    [.pigz, .optipng, .zlib, .pigz, .libpng, .optipng, .zlib]).plan)
  let expected ← run batch
  for _ in [:2] do
    let (result, trace) ← run block
    check (trace.length == 8) "expected one fetch and build per package"
    check ((← IO.ofExcept result, trace) == expected) "sharing changed results or registrations"

  -- The choice of the second request is made after the first returns.
  let choose (p : Nixpkgs.PackageSet) := p.plan do
    let z ← p.zlib
    if z.name == "dev" then p.pigz else p.optipng
  let dev : Output := {
    drv := ← IO.ofExcept (← path "import.drv").asDrv, name := "dev", out := ← path "import-dev"
  }
  let (result, trace) ← run (choose (pkgs.withOutput .zlib dev))
  check ((← IO.ofExcept result, trace) == (← run (Nixpkgs.pigz tools dev)))
    "overridden dependency was lost or the unused branch ran"
  let (result, trace) ← run (choose pkgs)
  check ((← IO.ofExcept result, trace) == (← run (← IO.ofExcept pkgs.optipng.plan)))
    "dynamic selection repeated zlib or leaked a previous run"

  -- A late graph error must preserve its diagnostic and stop the block.
  let broken := pkgs.withPackage .zlib [.pigz] (fun _ => pure)
  let (failure, trace) ← run (broken.plan do
    let _ ← broken.hello
    let _ ← broken.pigz
    broken.hello)
  let .error message := failure | throw (IO.userError "late cycle was ignored")
  check (trace.length == 2 && message.contains "pigz → zlib → pigz") "wrong late error"

/-- Compare complete recipe traces and returned outputs to hand-wired Lean
plans. No Nix evaluation or store registration takes place. -/
private def testGraph (dir : StoreDir) : IO Unit := do
  let tools := Nixpkgs.StdEnv.ofPaths "x86_64-linux" (← path "bash") (← path "stdenv")
  let packages := Nixpkgs.packages tools
  let compare (g : Nixpkgs.Graph) (targets : List String) (expected : Plan (List Output)) := do
    let plan ← IO.ofExcept ((g.compile targets).mapError toString)
    let actual ← (plan.run (recordRegistration dir)).run []
    let reference ← (expected.run (recordRegistration dir)).run []
    check (actual == reference) s!"compiled graph differs from explicit plan for {targets}"

  -- A broken branch must not affect unrelated targets.
  let broken := (packages.insert "loop" (.one "back" pure)).insert "back" (.one "loop" pure)
  let program ← IO.ofExcept ((broken.schedule ["pigz", "optipng", "zlib", "pigz"]).mapError toString)
  check (program.schedule.order == ["zlib", "pigz", "libpng", "optipng"]) "unexpected graph order"
  check (program.targets.map Fin.val == [1, 3, 0, 1]) "incorrect target slots"
  compare broken [] (pure [])
  compare broken ["pigz"] do
    let lib ← Nixpkgs.zlib tools
    return [← Nixpkgs.pigz tools lib]
  compare packages ["pigz", "optipng", "zlib", "pigz"] do
    let lib ← Nixpkgs.zlib tools
    let pig ← Nixpkgs.pigz tools lib
    let png ← Nixpkgs.libpng tools lib
    let opt ← Nixpkgs.optipng tools lib png
    return [pig, opt, lib, pig]

  let dev : Output := {
    drv := ← IO.ofExcept (← path "upstream.drv").asDrv, name := "dev", out := ← path "upstream-dev"
  }
  let imported := packages.insert "zlib" (.imported dev)
  compare imported ["optipng", "pigz"] do
    let png ← Nixpkgs.libpng tools dev
    return [← Nixpkgs.optipng tools dev png, ← Nixpkgs.pigz tools dev]
  let mixed := (packages.insert "alternate" (.imported dev)).insert "pigz"
    (.one "alternate" (Nixpkgs.pigz tools))
  compare mixed ["pigz", "optipng"] do
    let pig ← Nixpkgs.pigz tools dev
    let lib ← Nixpkgs.zlib tools
    let png ← Nixpkgs.libpng tools lib
    return [pig, ← Nixpkgs.optipng tools lib png]

  -- One slot can appear in multiple argument positions.
  let repeated := packages.insert "twice" (.two "zlib" "zlib" fun a b =>
    derivation { name := "pair", system := tools.system, builder := a, args := [b] })
  compare repeated ["twice"] do
    let z ← Nixpkgs.zlib tools
    return [← derivation { name := "pair", system := tools.system, builder := z, args := [z] }]

  let reject (g : Nixpkgs.Graph) (targets : List String) (expected : Nixpkgs.Graph.Error) : IO Unit :=
    match g.compile targets with
    | .error e => check (e == expected) s!"expected {expected}, got {e}"
    | .ok _ => throw (IO.userError s!"accepted invalid graph for {targets}")
  reject packages ["hello", "missing"] (.missing ["missing"])
  reject (packages.insert "libpng" (.one "absent" pure)) ["optipng"]
    (.missing ["optipng", "libpng", "absent"])
  reject (broken.insert "start" (.one "loop" pure)) ["start"] (.cycle ["loop", "back", "loop"])
  reject (packages.insert "zlib" (.one "zlib" pure)) ["pigz"] (.cycle ["zlib", "zlib"])

  -- Link without Darwin stages. Resolution of preferred outputs happens
  -- after the caller supplies the producer, including in nested attributes.
  let templates : Nixpkgs.Define Nixpkgs.Ref := do
    let lib ← Nixpkgs.Define.named "lib" <| Nixpkgs.Define.recipe "library" fun _ => {
      name := "library", system := tools.system, builder := "builder" }
    Nixpkgs.Define.recipe "app" fun _ => {
      name := "app", system := tools.system, builder := pkg!"{lib}/bin/tool"
      structuredAttrs := some [("nested", .obj [("paths", .array [.str (lib.prefer "dev")])])] }
  let (_, defs) := templates.run {}
  let g ← IO.ofExcept defs.graph
  let partialGraph := g.fallback (Thunk.mk fun _ => .error "unavailable definitions")
  let localOnly ← IO.ofExcept ((partialGraph.schedule ["app", "lib", "app"]).mapError toString)
  check (localOnly.schedule.order == ["lib", "app"]) "repeated local dependency"
  reject (partialGraph.insert "lib" (.one "external" pure)) ["app"]
    (.invalid ["app", "lib", "external"] "unavailable definitions")
  let some app ← IO.ofExcept (g "app") | throw (IO.userError "missing linked template")
  check (app.deps == ["lib"]) "multiple outputs should use one slot"
  let lib : Output := {dev with name := "out", out := ← path "library"}
  for supplied in [lib, {lib with siblings := [("dev", dev.out)]}] do
    compare (g.insert "lib" (.imported supplied)) ["app"] do
      let headers := (supplied.select? "dev").getD supplied
      return [← derivation {
        name := "app", system := tools.system, builder := nix!"{supplied}/bin/tool"
        structuredAttrs := some [("nested", .obj [("paths", .array [.str headers])])] }]
  let (_, duplicate) := (Nixpkgs.Define.named "lib" templates).run {}
  let invalid := Nixpkgs.PackageSet.ofDefinitions dir tools duplicate
  check (!(invalid.get ⟨"lib"⟩).plan.isOk) "duplicate graph names accepted"

/-- Distinct names may denote the same derivation after overriding a package.
Repeated uses affect string contents but must not multiply inputs. -/
private def testIdentities (dir : StoreDir) : IO Unit := do
  let defns : Nixpkgs.Define Unit := do
    let leaf := fun _ => ({name := "lib", system := "example", builder := "builder"} :
      Nixpkgs.RecipeTemplate)
    let a ← Nixpkgs.Define.named "left" (Nixpkgs.Define.recipe "lib" leaf)
    let b ← Nixpkgs.Define.named "right" (Nixpkgs.Define.recipe "lib" leaf)
    let _ ← Nixpkgs.Define.recipe "app" fun _ => {
      name := "app", system := "example", builder := pkg!"{b}:{a}:{b}"
      args := [a.ref "dev", b.ref "dev"] }
  let (_, defs) := defns.run {}
  let graph ← IO.ofExcept defs.graph
  let some app ← IO.ofExcept (graph "app") | throw (IO.userError "missing app")
  check (app.deps == ["right", "left"]) "incorrect first-use slot order"
  let drv ← IO.ofExcept (← path "lib.drv").asDrv
  let lib : Output := { drv, out := ← path "lib", siblings := [("dev", ← path "headers")] }
  let g := (graph.insert "right" (.imported lib)).insert "left" (.imported lib)
  let plan ← IO.ofExcept ((g.compile ["app"]).mapError toString)
  let (_, [job]) ← (plan.run fun job => do
    modify (job :: ·)
    pure lib : StateT (List Recipe) IO (List Output)).run []
    | throw (IO.userError "expected one consumer")
  let out := lib.out.path dir
  check (job.builder.render dir == s!"{out}:{out}:{out}") "lost a repeated interpolation"
  check (job.inputs == [.built drv "out", .built drv "dev"]) "wrong input order"
  let lowered ← IO.ofExcept (job.lower dir)
  let [producer] := lowered.drvs | throw (IO.userError "aliased producers weren't merged")
  check (producer.drv == drv && producer.outputs == ["dev", "out"]) "wrong output set"
  let src ← path "source"
  let changed := {job with args := [nix!"{src}:{src}", nix!"{src}"]}
  check ((← IO.ofExcept (changed.lower dir)).srcs == [src]) "repeated source input"
  -- The default label generated for a repeated stem can be an explicit
  -- declaration's literal name. Neither declaration may silently disappear.
  let collision : Nixpkgs.Define Unit := do
    for name in ["lib", "lib#2", "lib"] do
      let _ ← Nixpkgs.Define.recipe name fun _ => {name, system := "example", builder := "b"}
  let (_, bad) := collision.run {}
  check (bad.jobs.size == 3 && !bad.graph.isOk) "declaration labels overwrote an identity"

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

private def testGeneratedPaths : IO Unit := do
  -- The shape proof alone cannot distinguish digit order or the XOR folding rule.
  check (encodeNix32 ByteArray.empty == "" && encodeNix32 ⟨#[255]⟩ == "7z" &&
    encodeNix32 ⟨#[1, 2, 3]⟩ == "060h1") "unexpected Nix base32 digit order"
  let bytes : ByteArray := ⟨((List.range 32).map Nat.toUInt8).toArray⟩
  let hashPrefix := "2c91240g1q6hq50l2ha1q70w3ha1850l-"
  let drv := DrvPath.ofDigest bytes "demo" (by decide) (by decide)
  check (drv.val.base == hashPrefix ++ "demo.drv") "incorrect generated derivation path"
  let dir ← IO.ofExcept (StoreDir.parse "/custom")
  let ctx : ReadOnly.Context := ⟨dir, fun _ => bytes⟩
  let job : Recipe := {name := "demo", system := "test", builder := "builder", extraOutputs := ["dev"]}
  let ((out, _), _) ← IO.ofExcept ((ReadOnly.compute ctx job).run {})
  check (out.drv == drv && out.out.base == hashPrefix ++ "demo" &&
    (out.select? "dev").any (·.out.base == hashPrefix ++ "demo-dev")) "incorrect generated output paths"
  for bad in ["", "..-bad", "bad/name", String.ofList (List.replicate 212 'x')] do
    check (!(ReadOnly.textPath ctx bad "").isOk &&
      !(ReadOnly.filePath ctx bad ByteArray.empty false).isOk) "invalid source or text name accepted"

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

/-- A contextual string can retain dependencies absent from its rendered text. -/
private def testImport (dir : StoreDir) : IO Unit := do
  let src ← path "file"
  let drv ← IO.ofExcept (← path "producer.drv").asDrv
  let ctx := Json.mkObj [
    (src.path dir, json% {"path": true}),
    (drv.val.path dir, json% {"outputs": ["dev", "out"]})]
  let value ← IO.ofExcept (Nix.Value.decode dir (json% ["string", "x", $ctx]))
  check (!value.asString.isOk) "lost context through plain string conversion"
  let arg ← IO.ofExcept value.asBuildString
  let job : Recipe := {name := "use", system := "test", builder := "builder", args := [nix!"-{arg}"]}
  let spec ← IO.ofExcept (job.lower dir)
  check (spec.args == ["-x"] && spec.srcs == [src]) "import changed text or lost source input"
  let drvs := Json.mkObj [(drv.val.base, json% {"outputs": ["dev", "out"], "dynamicOutputs": {}})]
  check (inputDrvsJson spec.drvs == drvs) "lost named output context"
  let deep := Json.mkObj [(drv.val.path dir, json% {"allOutputs": true})]
  let deepString ← IO.ofExcept (Nix.Value.importString dir "" deep)
  check (deepString.inputs == [.deep drv]) "lost deep context"
  check (!(({job with args := [deepString]}).lower dir).isOk) "silently dropped deep context"
  let bad := json% ["derivation", $(src.path dir), "out", $(src.path dir)]
  check (!(Nix.Value.decode dir bad).isOk) "accepted non-derivation producer"

/-- Exercise the real evaluator without Nixpkgs, builds or store registration. -/
private def testEval : IO Unit := do
  let expr := r#"
    let d = derivation {
      name = "test"; system = "example"; builder = "builder";
      outputs = [ "out" "dev" ];
    }; in {
      output = d.dev;
      fragment = builtins.substring 0 1 d.dev.outPath;
      literal = builtins.unsafeDiscardStringContext d.dev.outPath;
      outPath = [ true null (-4) 3.5 { x = "ok"; } ];
      source = builtins.toFile "file" "test";
    }
  "#
  let (dir, v) ← Nix.eval expr {readOnly := true}
  let dep ← IO.ofExcept ((v.get "output").bind Nix.Value.asOutput)
  check (dep.name == "dev") "wrong output name"
  let part ← IO.ofExcept ((v.get "fragment").bind Nix.Value.asBuildString)
  check (part.render dir == "/" && part.inputs == [.built dep.drv "dev"]) "lost substring context"
  let literal ← IO.ofExcept ((v.get "literal").bind Nix.Value.asString)
  check (literal == dep.out.path dir) "literal path changed"
  let src ← IO.ofExcept ((v.get "source").bind Nix.Value.asBuildString)
  let [.source p] := src.inputs | throw (IO.userError "lost opaque input")
  check (src.render dir == p.path dir) "opaque path changed"
  let .list [.bool true, .null, .int (-4), .float _, inner] ← IO.ofExcept (v.get "outPath")
    | throw (IO.userError "nested values changed")
  check ((← IO.ofExcept ((inner.get "x").bind Nix.Value.asString)) == "ok") "wrong nested string"
  let (_, env) ← Nix.eval r#"
    let mk = name: derivation {inherit name; system = "example"; builder = "builder";};
    in (mk "env") // { shell = "${mk "bash"}/bin/bash"; ignored = throw "forced"; }
  "# {apply := Nixpkgs.StdEnv.project, readOnly := true}
  let tools ← IO.ofExcept (Nixpkgs.StdEnv.fromValue env)
  let [.built shell "out"] := tools.shell.inputs | throw (IO.userError "missing shell dependency")
  let [.built stdenv "out"] := tools.stdenv.inputs | throw (IO.userError "missing stdenv dependency")
  check (shell != stdenv && tools.system == "example") "incorrect stdenv projection"

/-- Exercise every recipe at arbitrary store roots, without Nix or a checkout. -/
private def testBootstrap (dir : StoreDir) : IO Unit := do
  let src ← Nixpkgs.Darwin.Sources.collect (fun file => path (file.replace "/" "-"))
    (← path "mirrors-list") ""
  let jobs ← IO.ofExcept (Nixpkgs.Darwin.plan src)
  let recordJob (job : Recipe) : StateT (List Recipe) IO Output := do
    let d ← IO.ofExcept (job.lower dir)
    check (d.outputs.names == "out" :: job.extraOutputs) s!"wrong outputs for {job.name}"
    if dir.path != "/nix/store" then
      check (!(d.registrationJson.compress.contains "/nix/store/")) s!"store leak in {job.name}"
    modify (job :: ·)
    let siblings ← job.extraOutputs.mapM fun name => do
      return (name, ← path (job.name ++ "-" ++ name))
    return { drv := ← IO.ofExcept (← path (job.name ++ ".drv")).asDrv,
             out := ← path job.name, siblings }
  let (result, trace) ← (jobs.run recordJob).run []
  let b ← IO.ofExcept result
  check (trace.length == 27 && (trace.map Recipe.name).eraseDups.length == 27)
    "expected exactly one registration per bootstrap package"
  let some wrapper := trace.find? (·.name == "bootstrap-stage0-clang-wrapper-boot")
    | throw (IO.userError "missing Clang wrapper")
  let clang ← IO.ofExcept (← path "bootstrap-stage0-clang.drv").asDrv
  check (wrapper.inputs.contains (.built clang "lib") && wrapper.inputs.contains (.built clang "out"))
    "Clang wrapper lost a named dependency in structured attributes"
  let pkg ← IO.ofExcept (b.packages dir).zlib.plan
  let (_, trace) ← (pkg.run recordJob).run []
  check (trace.head?.any fun j => j.inputs.contains (.built b.stage1.drv "out") &&
    j.inputs.contains (.built b.tools.drv "out")) "package did not use the bootstrapped environment"
  let files ← Nixpkgs.Darwin.Stage1.Files.collect (fun file => path (file.replace "/" "-"))
  let stage1 := Nixpkgs.Darwin.Stage1.packages dir src files b
  let targets := Nixpkgs.Darwin.Stage1.targets
  let allTools ← IO.ofExcept (stage1.select (targets.map Nixpkgs.Target.mk)).plan
  let (outputs, tools) ← (allTools.run recordJob).run []
  check (outputs.length == targets.length && tools.length == 86) "unexpected stage-1 closure"
  let bash ← IO.ofExcept (← path "bash-5.3p20.drv").asDrv
  let usesBash (package output : String) := tools.any fun j =>
    j.name == package && j.inputs.contains (.built bash output)
  check (usesBash "gettext-1.0" "dev" && usesBash "libtool-2.6.2" "out")
    "dependency lists and runtime shell interpolation select different Bash outputs"
  -- The two variants share their source and the full Autotools dependency chain.
  let variants := Nixpkgs.Darwin.Stage1.packages dir src files b fun c t => do
    let _ ← Nixpkgs.Define.named "staticBzip2"
      (c.bzip2 t.bzip2Source t.ac (enableStatic := true) (enableShared := false))
  let pair ← IO.ofExcept (variants.select [⟨"bzip2"⟩, ⟨"staticBzip2"⟩]).plan
  let (_, pairJobs) ← (pair.run recordJob).run []
  for name in ["bzip2-1.0.8.tar.gz", "autoreconf-hook", "gettext-1.0"] do
    check ((pairJobs.filter (·.name == name)).length == 1) s!"expected shared {name}"
  let [staticJob, sharedJob] := pairJobs.filter (·.name == "bzip2-1.0.8")
    | throw (IO.userError "expected both bzip2 variants")
  let attrs (job : Recipe) := (job.structuredAttrs.getD []).map fun (k, v) => (k, v.render dir)
  check ((attrs staticJob).lookup "configureFlags" == some (json% ["--enable-static", "--disable-shared"]) &&
    (attrs staticJob).lookup "dontDisableStatic" == some (.bool true) &&
    (attrs sharedJob).lookup "configureFlags" == some (json% []) &&
    (attrs sharedJob).lookup "dontDisableStatic" == some (.bool false))
    "bzip2 linking options did not reach the recipe"
  let perls := tools.filter (·.name == "perl-5.42.3")
  check (perls.length == 2 && (tools.filter (·.name == "perl-5.42.3.tar.gz")).length == 1)
    "Perl variants must share their source"
  let zlib ← IO.ofExcept (← path "zlib-1.4.drv").asDrv
  check (perls.all fun p => p.inputs.contains (.built zlib "dev") && p.inputs.contains (.built zlib "out"))
    "Perl lost zlib headers or libraries"
  let png ← IO.ofExcept stage1.libpng.plan
  let (_, pngJobs) ← (png.run recordJob).run []
  check (pngJobs.length == 5 && pngJobs.head?.any fun j =>
    j.inputs.contains (.built zlib "dev") && !j.inputs.contains (.built zlib "out"))
    "libpng selection must only pull zlib.dev and its own sources"
  let overridden ← IO.ofExcept (stage1.withOutput .zlib b.tools).libpng.plan
  let (_, badJobs) ← (overridden.run fun j => do
    if j.name == "libpng-apng-1.6.59" then
      modify (j :: ·)
      return b.tools
    recordJob j).run []
  let some bad := badJobs.head? | throw (IO.userError "missing overridden consumer")
  check (!(bad.lower dir).isOk) "missing dev output must fail lowering"
  let (missing, withMissingLib) ← (jobs.run fun j => do
    let o ← recordJob j
    return { o with siblings := [] }).run []
  check (!missing.isOk && withMissingLib.length < 27) "missing lib output should stop the bootstrap"

/-- Supply only source files and assign every recipe a fresh identity. Walking
back from the returned environment must reach every job and no unknown inputs. -/
private def testFinal (dir : StoreDir) : IO Unit := do
  let source (file : String) := path s!"source-{hash file}"
  let src ← Nixpkgs.Darwin.Sources.collect source (← path "mirrors-list") ""
  let files ← Nixpkgs.Darwin.FinalFiles.collect source fun name text => source (name ++ text)
  let output (name : String) (extra : List String) : IO Output := do
    let siblings ← extra.mapM fun k => do return (k, ← path s!"{name}-{k}")
    return {drv := ← IO.ofExcept (← path s!"{name}.drv").asDrv, out := ← path name, siblings}
  let record (job : Recipe) : StateT (List Recipe) IO Output := do
    let d ← IO.ofExcept (job.lower dir)
    if dir.path != "/nix/store" then
      check (!(d.registrationJson.compress.contains "/nix/store/")) s!"store leak in {job.name}"
    let index := (← get).length
    modify (job :: ·)
    output s!"{index}-{job.name}" job.extraOutputs
  let graph ← IO.ofExcept (Nixpkgs.Darwin.finalGraph dir src files)
  let root := "stage4.stdenv"
  let early ← IO.ofExcept ((graph.schedule ["stage1.libpng"]).mapError toString)
  check (early.size == 32 && early.schedule.order.contains "stage1.zlib" &&
    !early.schedule.order.contains "stage2.zlib") "stage-1 selection pulled in later stages"
  let cut ← IO.ofExcept (((graph.insert "stage1.zlib" (.imported (← output "zlib" []))).schedule
    ["stage1.libpng", "stage1.libpng"]).mapError toString)
  check (cut.size == 31 && cut.targets.map Fin.val == [30, 30])
    "overriding zlib should cut its source and preserve sharing"
  let all ← IO.ofExcept ((graph.schedule [root]).mapError toString)
  let order := all.schedule.order
  check (all.size == 503 && order.eraseDups.length == 503 && order.getLast? == some root)
    "one stdenv root must schedule 503 distinct producers"
  let cyclic := graph.insert "stage1.zlib" (.one root pure)
  let .error (.cycle _) := cyclic.schedule [root]
    | throw (IO.userError "cross-stage cycle escaped graph validation")
  let plan ← IO.ofExcept (Nixpkgs.Darwin.compileFinal graph)
  let (result, jobs) ← (plan.run record).run []
  let env ← IO.ofExcept result
  let final :: _ := jobs | throw (IO.userError "empty final plan")
  check (jobs.length == 503 && final.name == "stdenv-darwin") "unexpected final stdenv plan"
  -- The graph must expose every edge before any concrete store path exists.
  -- A nested plan or a dependency captured outside the graph would fail here.
  let mut producers : Std.HashMap String DrvPath := {}
  for key in order, job in jobs.reverse, index in [:jobs.length] do
    let some node ← IO.ofExcept (graph key) | throw (IO.userError s!"unknown node {key}")
    let expected ← node.deps.mapM fun k => do
      let some drv := producers[k]? | throw (IO.userError s!"unscheduled dependency {k} of {key}")
      pure drv
    let actual := (job.inputs.filterMap fun
      | .built drv _ => some drv
      | _ => none).eraseDups
    check (expected == actual) s!"package edges disagree with recipe inputs for {key}"
    let producer ← output s!"{index}-{job.name}" job.extraOutputs
    producers := producers.insert key producer.drv
  let count (name : String) := (jobs.filter (·.name == name)).length
  check (count "bash-5.3p20" == 2 && count "bash-5.3.tar.gz" == 1 &&
    count "perl-5.42.3.tar.gz" == 1) "bootstrap variants must share their source"
  let attrs := (← IO.ofExcept (final.lower dir)).env
  check (attrs.lookup "initialPath" |>.any fun value =>
    value.contains "bash-5.3p20" && !value.contains "bootstrap-tools") "unexpected final PATH"
  check (attrs.lookup "disallowedRequisites" |>.any (·.endsWith "-bootstrap-tools"))
    "final stdenv must exclude bootstrap tools"
  let [.built drv "out"] := env.stdenv.inputs | throw (IO.userError "missing stdenv")
  let [.built bash "out"] := env.shell.inputs | throw (IO.userError "missing Bash")
  check (drv.val.base.endsWith "-stdenv-darwin.drv" && bash.val.base.endsWith "-bash-5.3p20.drv")
    "wrong final environment outputs"
  -- The recording handler assigned indices in build order. Each reference
  -- must point backwards to a producer in the same plan.
  let mut needed := [drv]
  let mut index := jobs.length
  for job in jobs do
    index := index - 1
    let producer ← output s!"{index}-{job.name}" job.extraOutputs
    check (needed.contains producer.drv) s!"unreachable producer {job.name}"
    needed := needed.erase producer.drv
    for input in job.inputs do
      if let .built dep _ := input then
        unless needed.contains dep do needed := dep :: needed
  check needed.isEmpty "bootstrap depended on unknown or out-of-order producers"
  let hello ← IO.ofExcept (Nixpkgs.PackageSet.ofStdEnv dir env).hello.plan
  let (_, [pkg, _]) ← (hello.run record).run [] | throw (IO.userError "unexpected Hello plan")
  check (pkg.inputs.contains (.built drv "out") && pkg.inputs.contains (.built bash "out"))
    "consumer lost the final environment or shell"
  -- Replace a producer across stage boundaries and check both the recipe
  -- fields and the projected StdEnv. The original stage-1 Bash stays live.
  let replacement ← output "replacement-bash" ["dev"]
  let changed := graph.insert "stage2.bash" (.imported replacement)
  let overridePlan ← IO.ofExcept (Nixpkgs.Darwin.compileFinal changed)
  let (changedEnv, changedJobs) ← (overridePlan.run record).run []
  let changedEnv ← IO.ofExcept changedEnv
  check (changedEnv.shell.inputs == [.built replacement.drv "out"] &&
    (changedJobs.filter (·.name == "bash-5.3p20")).length == 1 &&
    changedJobs.head?.any (·.inputs.contains (.built replacement.drv "out")) &&
    changedJobs.any fun j => j.name == "bootstrap-stage3-stdenv-darwin" &&
      j.inputs.contains (.built replacement.drv "out"))
    "stage-2 Bash override did not reach both later stages"
  let (failure, _) ← (plan.run fun job => do
    let result ← record job
    if job.name == "bootstrap-stage0-clang" then return {result with siblings := []}
    return result).run []
  check (!failure.isOk) "missing clang.lib went undetected"

/-- A literal backslash followed by u0009 must survive Nix's JSON encoding.
The dummy digest is only used to exercise the serializer. -/
private def testStructuredEscapes : IO Unit := do
  let dir ← IO.ofExcept (StoreDir.parse "/opt/alternate/store")
  let ctx : ReadOnly.Context := ⟨dir, fun _ => ⟨Array.replicate 32 0⟩⟩
  let job : Recipe := {
    name := "escapes", system := "test", builder := "builder"
    structuredAttrs := some [("field", .str "tab\tliteral\\u0009")]
  }
  let ((_, bytes), _) ← IO.ofExcept ((ReadOnly.compute ctx job).run {})
  check (bytes.contains r"tab\\tliteral\\\\u0009") "incorrect structured JSON escaping"

/-- Evaluate upstream in a distinct physical store with the same logical store
directory. Even identical paths then refer to independently written files. -/
private def testBootstrapParity : IO Unit := IO.FS.withTempDir fun tmp => do
  let root ← Nixpkgs.Darwin.sourceRoot
  let (dir, src) ← Nixpkgs.Darwin.Sources.load root
  let plan ← IO.ofExcept (Nixpkgs.Darwin.plan src)
  let registerJob (job : Recipe) : StateT (List (String × String)) IO Output := do
    let o ← Nix.register dir job
    modify ((job.name ++ ".drv", o.drv.val.path dir) :: ·)
    return o
  let (result, actual) ← (plan.run registerJob).run []
  let b ← IO.ofExcept result
  let store := "local?root=" ++ (← IO.FS.realPath tmp).toString
  let expr := r#"
    let
      pkgs = import (builtins.toPath (builtins.getEnv "BOOTSTRAP_SOURCE")) {
        system = "aarch64-darwin";
        config = {};
        overlays = [];
      };
      find = env: if env.name == "bootstrap-stage1-stdenv-darwin"
        then env.drvPath else find env.__bootPackages.stdenv;
    in find pkgs.stdenv
  "#
  let expected ← IO.Process.run {
    cmd := "nix", args := #["eval", "--store", store, "--impure", "--raw", "--expr", expr]
    env := #[("BOOTSTRAP_SOURCE", some root.toString)]
  }
  let closure ← IO.Process.run {
    cmd := "nix-store", args := #["--store", store, "--query", "--requisites", expected]
  }
  let refs := (closure.splitOn "\n").filter (·.endsWith ".drv")
  check (refs.length == 27) s!"unexpected reference closure of {refs.length} derivations"
  for ref in refs do
    let name := ((← IO.ofExcept (StorePath.parse dir ref)).base.drop 33).toString
    let some file := actual.lookup name
      | throw (IO.userError s!"missing {ref}")
    let upstream ← IO.FS.readBinFile (tmp.toString ++ ref)
    let generated ← IO.FS.readBinFile file
    check (generated == upstream && file == ref) s!"derivation mismatch\n  Lean {file}\n  Nixpkgs {ref}"
  check (actual.length == refs.length && b.stage1.drv.val.path dir == expected)
    "extra registrations or wrong final environment"
  IO.println s!"{refs.length} byte-identical Darwin bootstrap derivations at {Nixpkgs.Darwin.revision}"

public def main (args : List String) : IO Unit := do
  for root in ["/opt/alternate/store", "/nix/store", "/"] do
    let dir ← IO.ofExcept (StoreDir.parse root)
    testPaths dir
    testLowering dir
    testHello dir
    testComposition dir
    testPackageSet dir
    testRequests dir
    testGraph dir
    testIdentities dir
    testImport dir
    testBootstrap dir
    testFinal dir
  testGeneratedPaths
  testSpec
  testStructuredEscapes
  match args with
  | [] => pure ()
  | ["--eval"] => testEval
  | ["--bootstrap"] => testBootstrapParity
  | ["--store", root] => testStore (← IO.ofExcept (StoreDir.parse root))
  | _ => throw (IO.userError "usage: lake test [-- --eval | --bootstrap | --store DIRECTORY]")
  IO.println "Nix path, derivation, recipe and package graph tests passed"
