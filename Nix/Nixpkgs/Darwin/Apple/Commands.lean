module

public import Nixpkgs.Darwin.Apple.Environment

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Apple
public section

/-- Private headers are assembled from several releases, including the kernel
sources. Reuse the raw releases before building any of the dependent programs. -/
structure HeaderSources where
  xnu : Output
  libplatform : Output
  libc : Output

def HeaderSources.fetch (e : BuildEnv) : Plan HeaderSources := do
  return ⟨← Release.xnu.fetch e, ← Release.libplatform.fetch e, ← Release.Libc.fetch e⟩

def HeaderSources.vars (h : HeaderSources) : Env :=
  [("xnu", h.xnu), ("libplatform", h.libplatform), ("Libc", h.libc)]

def advancedCommands (apple : Context) (noCC : BuildEnv) (f : Files)
    (t : Tools) (p : Inputs) (h : HeaderSources) (xo : Output) : Plan Output := do
  let headers ← privateHeaders noCC .adv_cmds (include_str "phases/adv_cmds-headers.sh") h.vars
  -- Restore colldef and mklocale for the older locale data used in the bootstrap.
  let commit := "6bed8737a34dbb54782a18f47dccf933a9967a12"
  let url := s!"https://github.com/apple-oss-distributions/adv_cmds/commit/{commit}.patch?full_index=1"
  let patch ← apple.fetchEnv.fetchPatch p.patchutils url
    ⟨.sha256, "zDXYuYRak9t9ZnAacl3h5i36g7Law/fLdTKf+YDeRUk=", by decide⟩
    (includes := ["colldef/*", "mklocale/*"]) (revert := true)
  let flags := nix!"-I{headers}/include -Wno-error=incompatible-pointer-types"
  mkAppleDerivation apple t .adv_cmds f.adv "sha256-L27TYv2zdKx0WKTBgHSv9Q0FCwrW4o83EmtDyqFM1fs=" [
    ("patches", paths [patch]), ("postPatch", .str (include_str "phases/adv_cmds-post-patch.sh")),
    ("postInstall", .str "moveToOutput bin/ps \"$ps\"\nln -s \"$ps/bin/ps\" \"$out/bin/ps\"\n")]
    [p.bison, p.flex, t.pkgConfig] [xo, p.ncurses] [("NIX_CFLAGS_COMPILE", .str flags)] ["out", "ps", "man"]

def availability (apple : Context) (f : Files) (p : Inputs) (xnu : Output) : Plan Output := do
  let r := Release.AvailabilityVersions
  let install := phase (include_str "phases/availability-install.sh")
    [("python", p.python), ("sed", p.gnused), ("xnu", xnu)]
  apple.build r.name r.version (← r.fetch apple.fetchEnv) [
    ("releaseName", .str r.name), ("patches", sourcePaths [f.availabilityPatch]),
    ("buildInputs", inputs [p.bash]), ("nativeBuildInputs", inputs [p.unifdef]),
    ("installPhase", .str install)] (env := mainProgram "gen-headers") (parallel := false)

def systemCommands (apple : Context) (noCC : BuildEnv) (f : Files) (t : Tools)
    (p : Inputs) (h : HeaderSources) (util pam : Output) : Plan Output := do
  let gen ← availability apple f p h.xnu
  let headers ← privateHeaders noCC .system_cmds (include_str "phases/system_cmds-headers.sh") (h.vars ++ ([
    ("availability", gen), ("sdkVersion", "14.4"),
    ("OpenDirectory", ← Release.OpenDirectory.fetch apple.fetchEnv),
    ("libmalloc", ← Release.libmalloc.fetch apple.fetchEnv)] : Env))
  let hook ← noCC.setupHook "apple-sdk-private-frameworks-hook" f.frameworksHook
  let configure := "export NIX_CFLAGS_COMPILE+=\" -iframework $SDKROOT/System/Library/Frameworks/OpenDirectory.framework/Frameworks\"\n"
  mkAppleDerivation apple t .system_cmds f.systemCmds "sha256-/JFbwYJA2sx3F+ihyxemZX/LK3y5HLZSbQFDdvctzmQ=" [
    ("patches", sourcePaths [f.systemPatch]), ("postPatch", .str (include_str "phases/system_cmds-post-patch.sh")),
    ("preConfigure", .str configure)] [t.pkgConfig] [hook, util, p.ncurses, pam]
    [("NIX_CFLAGS_COMPILE", .str (nix!"-I{headers}/include"))] ["out"]

/-- top-level/unixtools.nix exposes a single executable and its man pages.
For ps the provider is the dedicated ps output of adv_cmds. -/
def singleBinary (e : BuildEnv) (cmd : String) (r : Release) (provider : BuildString) : Plan Output :=
  let command := phase (include_str "phases/unixtool.sh") [
    ("cmd", cmd), ("bin", nix!"{provider}/bin/{cmd}"), ("manDir", nix!"{provider}/share/man")]
  e.legacy s!"{cmd}-{r.name}-{r.version}" [
    ("pname", r.name), ("version", r.version), ("NIX_MAIN_PROGRAM", cmd),
    ("preferLocalBuild", "1"), ("passAsFile", "buildCommand"), ("buildCommand", command),
    ("enableParallelBuilding", "1"), ("enableParallelChecking", "1"), ("enableParallelInstalling", "1")]

def sysctl (e : BuildEnv) (systemCmds : Output) : Plan Output :=
  singleBinary e "sysctl" .system_cmds systemCmds

end
end Nixpkgs.Darwin.Apple
