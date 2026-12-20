module

public import Nixpkgs.Darwin.PkgConfig

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Native.Kyua

public structure Files where
  luaPatches : List SourceRef
  luaUtils : SourceRef
  luaHook : SourceRef
  kyuaHook : SourceRef

public def Files.collect {m : Type → Type} [Monad m] (add : String → m SourceRef)
    (text : String → String → m SourceRef) : m Files := do
  let lua file := add ("development/interpreters/lua-5/" ++ file)
  return {
    luaPatches := ← ["CVE-2022-28805.patch", "5.2.darwin.patch"].mapM lua
    luaUtils := ← lua "utils.sh"
    luaHook := ← text "lua-setup-hook"
      "source @out@/nix-support/utils.sh\naddEnvHooks \"$hostOffset\" luaEnvHook\n"
    kyuaHook := ← add "by-name/ky/kyua/kyua-check-hook.sh" }

/-- Lua 5.2 compatibility build used by Lutok. -/
private def lua (c : Context) (noCC : BuildEnv) (files : Files) (wrapper readline : Ref) :
    Define Ref := do
  let series := "5.2"
  let version := series ++ ".4"
  let name := s!"lua-{version}.tar.gz"
  let src ← c.fetchEnv.fetch name ["https://www.lua.org/ftp/" ++ name]
    ⟨.sha256, "ueLkqtZ4mztjoFbUQveznw7Pyjrg8fwK5OlhRAG2n0s=", by decide⟩ (legacyHash := true)
  let cpaths := [s!"lib/lua/{series}/?.so"]
  let paths := [s!"share/lua/{series}/?.lua", s!"share/lua/{series}/?/init.lua"]
  -- Both the search paths in the script and the substitute command need quoting.
  let quote (s : String) := "'" ++ s.replace "'" "'\\''" ++ "'"
  let args (xs : List String) := quote (String.intercalate " " (xs.map quote))
  let utils ← PkgConfig.replace noCC "utils.sh" files.luaUtils [
    ("luacpathsearchpaths", args cpaths), ("luapathsearchpaths", args paths)]
  let configure := phase r##"runHook preConfigure

makeFlagsArray+=(CFLAGS='-O2 -fPIC -DLUA_COMPAT_ALL $(SYSCFLAGS)' )
makeFlagsArray+=(CC="$CC")

installFlagsArray=( TO_BIN="lua luac" INSTALL_DATA='cp -d' \
  TO_LIB="liblua.@version@.dylib" )

runHook postConfigure
"## [("version", version)]
  let post := phase (include_str "lua-install.sh")
    [("utils", utils), ("series", series), ("short", series.replace "." ""), ("version", version)]
  let flags := [s!"INSTALL_TOP={outPlaceholder}", s!"INSTALL_MAN={outPlaceholder}/share/man/man1",
    "R=" ++ version, "LDFLAGS=-fPIC", "V=" ++ series, "PLAT=macosx", "CC=cc", "RANLIB=ranlib", "MYLIBS=-lncurses"]
  c.build "lua" version src [
    ("LuaPathSearchPaths", strings paths), ("LuaCPathSearchPaths", strings cpaths),
    ("setupHook", .str files.luaHook), ("nativeBuildInputs", inputs [wrapper]), ("buildInputs", inputs [readline]),
    ("patches", sourcePaths files.luaPatches), ("postPatch", .str (include_str "lua-patch.sh")),
    ("makeFlags", strings flags), ("configurePhase", .str configure), ("postInstall", .str post)]
    ["out", "doc"] (mainProgram "lua" ++ [("luaversion", .str series), ("pkgversion", .str version)]) false

private def installCheck : TemplateAttr :=
  .str "runHook preInstallCheck\nHOME=$TMPDIR PATH=$out/bin:$PATH kyua test\nrunHook postInstallCheck\n"

private def atf (c : Context) (src ac : Ref) (runner : Option Ref) : Define Ref :=
  let skip := r##"# Can’t find `c_helpers` in the work folder.
substituteInPlace test-programs/Kyuafile \
  --replace-fail 'atf_test_program{name="srcdir_test"}' ""
substituteInPlace atf-c/detail/process_test.c \
  --replace-fail 'ATF_TP_ADD_TC(tp, status_coredump);' ""
"##
  c.build "atf" "0.23" src [
    ("nativeBuildInputs", inputs (ac :: runner.toList)),
    ("configureFlags", .array [.str (pkg!"ATF_SHELL={shell c.host.bash}")]),
    ("makeFlags", strings ["CXXFLAGS=-std=c++14"]), ("doInstallCheck", flag runner.isSome),
    ("postPatch", .str (if runner.isSome then skip else "")), ("postInstall", .str "rm -r $out/tests\n"),
    ("installCheckPhase", installCheck)] (env := mainProgram "atf-sh")

private def lutok (c : Context) (src atf ac pkg lua : Ref) (runner : Option Ref) : Define Ref :=
  c.build "lutok" "0.4" src [
    ("nativeBuildInputs", inputs ([atf, ac, pkg] ++ runner.toList)), ("propagatedBuildInputs", inputs [lua]),
    ("buildInputs", inputs (if runner.isSome then [atf] else [])),
    ("makeFlags", strings ["CXXFLAGS=-std=c++11"]), ("doCheck", flag runner.isSome)] ["out", "dev"]

private def kyua (c : Context) (files : Files) (src atf ac pkg lutok sqlite : Ref) (check : Bool) :=
  let patch := (include_str "kyua-patch.sh") ++ if check then include_str "kyua-skip-tests.sh" else ""
  c.build "kyua" "0.13-unstable-2024-01-22" src [
    ("setupHooks", .str files.kyuaHook), ("postPatch", .str patch),
    ("nativeBuildInputs", inputs ([atf, ac, pkg] ++ if check then [sqlite] else [])),
    ("buildInputs", inputs ([lutok, sqlite] ++ if check then [atf] else [])),
    ("makeFlags", strings ["CXXFLAGS=-std=c++11"]), ("doInstallCheck", flag check),
    ("installCheckPhase", installCheck)] (env := mainProgram "kyua")

/-- ATF is tested by Kyua, Kyua needs Lutok, and Lutok is tested by both.
Bootstrap each without tests, then rebuild in reverse order with tests. -/
public def define (c : Context) (noCC : BuildEnv) (files : Files)
    (ac pkg makeBinaryWrapper readline sqlite : Ref) : Define Ref := do
  let lua ← lua c noCC files makeBinaryWrapper readline
  let atfSrc ← c.fetchEnv.github "freebsd" "atf" "atf-0.23"
    ⟨.sha256, "g9cXeiCaiyGQXtg6eyrbRQpqk4VLGSFuhfPB+ynbDIo=", by decide⟩ (tag := true)
  let lutokSrc ← c.fetchEnv.github "freebsd" "lutok" "lutok-0.4"
    ⟨.sha256, "awAFxx9q8dZ6JO1/mShjhJnOPTLn1wCT4VrB4rlgWyg=", by decide⟩
  let kyuaSrc ← c.fetchEnv.github "freebsd" "kyua" "c85354e09ad93a902c9e8a701c042c045ec2a5b7"
    ⟨.sha256, "fZ0WFgOTj8Gw8IT5O8DnuaNyZscKpg6B94m+l5UoZGc=", by decide⟩ (unpadded := true)
  let basic ← Define.inScope "unchecked" (atf c atfSrc ac none)
  let binding := lutok c lutokSrc basic ac pkg lua
  let testRunner := kyua c files kyuaSrc basic ac pkg
  let first ← Define.inScope "unchecked" do testRunner (← binding none) sqlite false
  let final ← testRunner (← binding (some first)) sqlite true
  atf c atfSrc ac (some final)

end Nixpkgs.Darwin.Native.Kyua
