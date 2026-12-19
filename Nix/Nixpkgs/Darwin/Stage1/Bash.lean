module

public import Nixpkgs.Darwin.Stage1.Environment

open Nix
namespace Nixpkgs.Darwin.Stage1

private def Archive.bash : Archive := ⟨"bash-5.3.tar.gz",
  ["mirror://gnu/bash/bash-5.3.tar.gz"],
  ⟨.sha256, "DVzYaWX4aaJs9k9Lcb57lvkKO6iz104n6OnZ1VUPMbo=", by decide⟩⟩

private def Archive.bison : Archive := ⟨"bison-3.8.2.tar.gz",
  ["mirror://gnu/bison/bison-3.8.2.tar.gz"],
  ⟨.sha256, "BsnhO99+sk1M62tZIFpPZ8LH5yExGWREMP6C+9FKCrs=", by decide⟩⟩

private def bashPatchHashes : List Hash := [
  ⟨.sha256, "H2CENDZK+GubRciw6j+zsWX7gw0naX5s38esF97jKH8=", by decide⟩,
  ⟨.sha256, "44VUigATB2XseTilb73KUkR6tB+ryVol8ZreUn4oIAE=", by decide⟩,
  ⟨.sha256, "8kXZx9w/WiDYS1PSSTNHR5QJNvCdyX4dy4n8OrN9YO0=", by decide⟩,
  ⟨.sha256, "lZHSRQRVKfMvCBL5QYC52c6QI/WnZcA5uFLl38mXR9A=", by decide⟩,
  ⟨.sha256, "zKHvUtu/QzvJjjMmm2SyyBQCjv4lOL4eLJo3fakLyZ0=", by decide⟩,
  ⟨.sha256, "KRGa3e/tjv+Rrjf9UYIsMXgO4w1KKDdulgAnBsmV/xA=", by decide⟩,
  ⟨.sha256, "wJdrv/+hRTx8/dYgWPIGoxhWj/LWkPXU+gSHk/o+spk=", by decide⟩,
  ⟨.sha256, "CXzXI8v7iQdnSsMiFAY6P9hSgmV+xbTlRNLA9xllP7Q=", by decide⟩,
  ⟨.sha256, "7uMP54pLDLL+IOAQ4AMIiZz8YT4HdOuzyFV6FVLyT4w=", by decide⟩,
  ⟨.sha256, "z3bxzOLqMAwYv/nwAtIfKAzJMazRfChRgRC5P+bnJWk=", by decide⟩,
  ⟨.sha256, "Apjfj16iox075D7X0mnFs8fDQt1bVwvqf2TWbcu+dTE=", by decide⟩,
  ⟨.sha256, "1xN5s5vrrtrxI0FEFOd/tFigpDua0xFllMbffKZ1RXM=", by decide⟩,
  ⟨.sha256, "BC+c2pZ+JL9CEZRGl0Qek9Bv9CtLmYYpqYobJJJ58gA=", by decide⟩,
  ⟨.sha256, "vUNgtAHThQfjWHg9ythTapnGeJ8NOlvQz7jEo0FEaWw=", by decide⟩,
  ⟨.sha256, "Vbec7uL8J/Z2fu1pfpOafrL+KijAFVa9dfGNWBAU9G4=", by decide⟩,
  ⟨.sha256, "nqKbJmt9JMs00P8/HEYx5NUnv+LR7xXRfNuSS/Me92c=", by decide⟩,
  ⟨.sha256, "RDuSe0XBVYynIFJBD4uPblFSthftcHBhongdQ3Ww0cM=", by decide⟩,
  ⟨.sha256, "rnFddsUDQdfXCV6ajS7u0cqVRhUsKscokgb5DPMKxpc=", by decide⟩,
  ⟨.sha256, "olxYHk0AV96jgzkYQ4qTDi6G7kxtwX/hUme38Ey8Tj0=", by decide⟩,
  ⟨.sha256, "3yF+06kSKqIobZtnu+NIZhtqnbJitYDCkVDa5V1TKJY=", by decide⟩]

private def bashPatches (env : BuildEnv) : Plan (List Output) :=
  bashPatchHashes.zipIdx.mapM fun (hash, i) =>
    let digits := toString (i + 1)
    let name := "bash53-" ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits
    env.fetch name ["mirror://gnu/bash/bash-5.3-patches/" ++ name] hash (legacyHash := true)

namespace Context
public section

def bash (c : Context) (update bison : Output) : Plan Output := do
  let src ← Archive.bash.fetch c.fetchEnv
  let patches ← bashPatches c.fetchEnv
  let flags := r#"-DSYS_BASHRC="/etc/bashrc"
-DSYS_BASH_LOGOUT="/etc/bash_logout"
-DDEFAULT_PATH_VALUE="/no-such-path"
-DSTANDARD_UTILS_PATH="/no-such-path"
-DDEFAULT_LOADABLE_BUILTINS_PATH="@out@/lib/bash:."
-DNON_INTERACTIVE_LOGIN_SHELLS
-DSSH_SOURCE_BASHRC
-std=c23
"# |>.replace "@out@" outPlaceholder
  c.build "bash" "5.3p20" src (hardening "format" ++ [
    ("configureFlags", strings ["--without-bash-malloc", "--disable-readline"]),
    ("depsBuildBuild", paths [c.boot.cc]), ("nativeBuildInputs", paths [update, bison, c.boot.bintools]),
    ("patchFlags", strings ["-p0"]), ("patch_suffix", .str "p20"),
    ("patches", .array (patches.map (fun (p : Output) => Attr.str p) ++ [.str c.files.bashPatch])),
    ("postFixup", .str "rm -rf \"$out/share\" \"$out/bin/bashbug\"\n"),
    ("postInstall", .str "ln -s bash \"$out/bin/sh\"\nrm -f $out/lib/bash/Makefile.inc\n"),
    ("separateDebugInfo", flag true)]) ["out", "dev", "man", "doc", "info"]
    (mainProgram "bash" ++ [("NIX_CFLAGS_COMPILE", .str flags)])

def bison (c : Context) (m4 perl : Output) : Plan Output := do
  c.build "bison" "3.8.2" (← Archive.bison.fetch c.fetchEnv) [
    ("configureFlags", strings ["--build=arm64-apple-darwin", "--host=arm64-apple-darwin"]),
    ("configurePlatforms", strings ["build", "host"]), ("nativeBuildInputs", paths [m4, perl]),
    ("postFixup", .str "patchShebangs --build $out/bin/yacc\n"), ("propagatedBuildInputs", paths [m4])]

end
end Context
end Nixpkgs.Darwin.Stage1
