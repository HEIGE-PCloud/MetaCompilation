module

public import Nixpkgs.Darwin.Environment

open Nix
namespace Nixpkgs.Darwin.BuildEnv

public def fetch (e : BuildEnv) (name : String) (urls : List String) (hash : Hash)
    (recursive := false) (postFetch := "") (downloadToTemp := false)
    (extraTools : List Output := []) (extra : Attrs := []) (legacyHash := false) : Plan Output :=
  let vars := ["http_proxy", "https_proxy", "ftp_proxy", "all_proxy", "no_proxy"]
  let impure := vars ++ vars.map String.toUpper ++ ["NIX_SSL_CERT_FILE", "NIX_CURL_FLAGS",
    "NIX_HASHED_MIRRORS", "NIX_CONNECT_TIMEOUT"] ++ mirrorNames.map ("NIX_MIRRORS_" ++ ·)
  let hashes : Attrs := if legacyHash then
      let encoded := encodeNix32 hash.bytes
      [("hash", .str (hash.algorithm.name ++ ":" ++ encoded)), ("outputHash", .str encoded),
       ("outputHashAlgo", .str hash.algorithm.name)]
    else [("hash", .str hash.sri), ("outputHash", .str hash.sri)]
  let fields : Attrs := hashes ++ [
    ("urls", strings urls),
    ("outputHashMode", .str (if recursive then "recursive" else "flat")),
    ("mirrorsListFile", .str e.src.mirrors), ("impureEnvVars", strings impure),
    ("curlOpts", .str ""), ("curlOptsList", .array []), ("nixpkgsVersion", .str "27.05"),
    ("downloadToTemp", flag downloadToTemp), ("postFetch", .str postFetch),
    ("nativeBuildInputs", paths (e.tools :: extraTools)), ("executable", flag false),
    ("preferHashedMirrors", flag false), ("preferLocalBuild", flag true), ("showURLs", flag false)]
  let mode := if recursive then [("recursiveHash", flag true)] else []
  let fields := fields.filter fun field => !(extra.map Prod.fst).contains field.1
  e.structured name (fields ++ mode ++ extra) [("SSL_CERT_FILE", .str "/no-cert-file.crt")]
    (script := e.src.fetchBuilder) (fixed := some (if recursive then .nar else .flat, hash))

/-- The pinned bootstrap uses both the original and the full-index patch utilities. -/
public def fetchPatch (e : BuildEnv) (tool : Output) (url : String) (hash : Hash)
    (name := "") (includes excludes : List String := []) (revert := false)
    (relative := "") (decode := "cat") : Plan Output :=
  -- lib.strings.escapeShellArg leaves only simple, nonempty arguments bare.
  let escape (s : String) :=
    if !s.isEmpty && s.toList.all (fun c => c.isAlphanum || ",._+:@%/-".contains c) then s
    else "'" ++ s.replace "'" "'\\''" ++ "'"
  let options (key : String) (xs : List String) :=
    String.intercalate " " (xs.map fun x => key ++ " " ++ escape x)
  let subdir := if relative.isEmpty then "" else "-p1 -i " ++ escape relative ++ "/'*'"
  let strip := if relative.isEmpty then 0 else 1 + (relative.splitOn "/").length
  let prefixes := if relative.isEmpty then "" else
    "--addoldprefix=a/'' \\\n--addnewprefix=b/'' \\\n"
  let normalize := (include_str "phases/fetch-patch.sh").replace "@decode@" decode
    |>.replace "@escaped@" (escape decode) |>.replace "@relative@" subdir
    |>.replace "@strip@" (toString strip) |>.replace "@prefix@" prefixes
    |>.replace "@includes@" (options "-i" includes) |>.replace "@excludes@" (options "-x" excludes)
  let reverse := if revert then "interdiff \"$out\" /dev/null > \"$tmpfile\"\nmv \"$tmpfile\" \"$out\"\n" else ""
  let name := if name.isEmpty then (url.splitOn "/").getLast?.getD "" else name
  e.fetch name [url] hash (postFetch := normalize ++ reverse) (extraTools := [tool])

public def configFile (e : BuildEnv) (file : String) (hash : Hash) : Plan Output :=
  let rev := "948ae97ca5703224bd3eada06b7a69f40dd15a02"
  e.fetch (file ++ "-948ae97") [s!"https://git.savannah.gnu.org/cgit/config.git/plain/{file}?id={rev}"] hash

public def gnuConfig (e : BuildEnv) (guess sub : Output) (runtimeShell := e.tools) : Plan Output :=
  let unpack := nix!"runHook preUnpack\ncp {guess} ./config.guess\ncp {sub} ./config.sub\nchmod +w ./config.sub ./config.guess\nrunHook postUnpack\n"
  let fixup := phase r##"runHook preFixup
if [[ -z "${dontPatchShebangs-}" ]]; then
  substituteInPlace $out/config.guess \
    --replace-fail '#! /bin/sh' '#!@shell@'
  substituteInPlace $out/config.sub \
    --replace-fail '#! /bin/sh' '#!@shell@'
fi
runHook postFixup
"## [("shell", shell runtimeShell)]
  e.structured "gnu-config-2024-01-01" (package "gnu-config" "2024-01-01" ++ [
    ("dontBuild", flag true), ("dontConfigure", flag true),
    ("dontUpdateAutotoolsGnuConfigScripts", flag true), ("unpackPhase", .str unpack),
    ("installPhase", .str "runHook preInstall\ninstall -Dm755 ./config.guess $out/config.guess\ninstall -Dm755 ./config.sub $out/config.sub\nrunHook postInstall\n"),
    ("fixupPhase", .str fixup)])

public def setupHook (e : BuildEnv) (name : String) (script : StorePath)
    (subst : Env := []) (propagated : List Output := [])
    (propagatedAttrs : Attr := paths propagated) : Plan Output :=
  let command := nix!"mkdir -p $out/nix-support\ncp {script} $out/nix-support/setup-hook\nrecordPropagatedDependencies\n"
  let flags := String.join (subst.map fun x => " --subst-var " ++ x.1)
  let cmd := if subst.isEmpty then command else
    command ++ nix!"substitute {script} $out/nix-support/setup-hook{flags}\n"
  e.structured name (package name envVersion ++ [
    ("buildCommand", .str cmd), ("passAsFile", strings ["buildCommand"]),
    ("propagatedBuildInputs", propagatedAttrs)] ++ subst.map fun x => (x.1, .str x.2))
    (parallel := true)

public def sdkArchive (e : BuildEnv) (cpio pbzx : Output) (version url timestamp : String)
    (hash : Hash) : Plan Output :=
  let post := (include_str "phases/fetch-sdk.sh").replace "@version@" version
  e.fetch ("macOS-SDK-" ++ version) [url, s!"https://web.archive.org/web/{timestamp}/{url}"] hash
    (recursive := true) (postFetch := post)
    (extraTools := [cpio, pbzx]) (extra := package "macOS-SDK" version)

public def sdk14 (e : BuildEnv) (cpio pbzx : Output) : Plan Output :=
  let url := "https://swcdn.apple.com/content/downloads/14/48/052-59890-A_I0F5YGAY0Y/p9n40hio7892gou31o1v031ng6fnm9sb3c/CLTools_macOSNMOS_SDK.pkg"
  e.sdkArchive cpio pbzx "14.4" url "20250211001355"
    ⟨.sha256, "QozDiwY0Czc0g45vPD7G4v4Ra+3DujCJbSads3fJjjM=", by decide⟩

public def sdkSource (e : BuildEnv) : Plan Output := e.sdk14 e.tools e.tools

public def github (e : BuildEnv) (owner repo ref : String) (hash : Hash)
    (tag := false) (legacyHash := false) (name := "source") (unpadded := false) : Plan Output :=
  -- A fetcher's original SRI spelling is part of the derivation.
  let sri := hash.sri.replace "=" ""
  let overrides : Attrs := if unpadded then [("hash", .str sri), ("outputHash", .str sri)] else []
  let rev := if tag then "refs/tags/" ++ ref else ref
  e.fetch name [s!"https://github.com/{owner}/{repo}/archive/{rev}.tar.gz"] hash
    (recursive := true) (postFetch := include_str "phases/fetch-headers.sh")
    (downloadToTemp := true) (extra := overrides ++ [
      ("extension", .str "tar.gz"), ("githubBase", .str "github.com"), ("owner", .str owner),
      ("repo", .str repo), ("rev", .str rev), (if tag then "tag" else "revCustom", .str ref), ("stripRoot", flag true)])
    (legacyHash := legacyHash)

public def headerSource (e : BuildEnv) : Plan Output :=
  e.github "matthewbauer" "CoreSymbolication" "24c87c23664b3ee05dc7a5a87d647ae476a680e4"
    ⟨.sha256, "PzvLq94eNhP0+rLwGMKcMzxuD6MlrNI7iT/eV0obtSE=", by decide⟩

public def headers (e : BuildEnv) (src : Output) : Plan Output :=
  e.legacy "CoreSymbolication-0-unstable-2018-06-17" [
    ("pname", "CoreSymbolication"), ("version", "0-unstable-2018-06-17"), ("src", src),
    ("patches", join " " (e.src.patches.map fun (p : StorePath) => (p : BuildString))),
    ("dontBuild", "1"), ("installPhase", "mkdir -p \"$out/include\"\ncp *.h \"$out/include\"\n")]

public def sdkHook (e : BuildEnv) : Plan Output :=
  e.legacy "sdk-hook.sh" [("allowSubstitutes", ""), ("preferLocalBuild", "1"),
    ("src", e.src.sdkHook), ("substitutions", "--subst-var-by sdkVersion '14 4'")]
    (script := e.src.substitute)

public def buildSDK (e : BuildEnv) (src hook headers jq llvm : Output)
    (propagate : BuildString := "") (extra : Attrs := []) : Plan Output :=
  let setup := Attr.str "platformPath=$out/Platforms/MacOSX.platform\nsdkpath=$platformPath/Developer/SDKs\n"
  let build := phase (include_str "phases/build-sdk.sh")
    [("headers", headers), ("removePackages", e.src.removePackages), ("propagate", propagate)]
  e.structured "apple-sdk-14.4" (package "apple-sdk" "14.4" ++ [
    ("src", .str src), ("setupHooks", .array [.str e.src.role, .str hook]),
    ("nativeBuildInputs", paths [jq, llvm]), ("dontConfigure", flag true),
    ("preBuild", setup), ("preInstall", setup), ("buildPhase", .str build),
    ("installPhase", .str (include_str "phases/install-sdk.sh"))] ++ extra)

public def appleSDK (e : BuildEnv) (src hook headers llvm : Output) : Plan Output :=
  e.buildSDK src hook headers e.tools llvm

public def expandParams (e : BuildEnv) (sdk : Option Output := none) : Plan Output :=
  let cc : BuildString := match sdk with
    | none => ""
    | some sdk => nix!"CC={e.tools}/bin/clang\nexport SDKROOT={sdk}/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk\n"
  e.structured "expand-response-params" [
    ("src", .str e.src.expand), ("unpackPhase", .str "cp \"$src\" expand-response-params.c\nsrc=$PWD\n"),
    ("buildPhase", .str (cc ++ ("NIX_CC_USE_RESPONSE_FILE=0 \"$CC\" -std=c99 -O3 -o \"expand-response-params\" expand-response-params.c\n" : BuildString))),
    ("installPhase", .str "mkdir -p $prefix/bin\nmv expand-response-params $prefix/bin/\n")]
    [("NIX_MAIN_PROGRAM", .str "expand-response-params")] (parallel := true)

end Nixpkgs.Darwin.BuildEnv
