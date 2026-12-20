module

public import Nixpkgs.Darwin.Stage1.Autotools
public import Nixpkgs.Darwin.Stage1.Bash
public import Nixpkgs.Darwin.Stage1.DarwinTools
public import Nixpkgs.Darwin.Stage1.Compression
public import Nixpkgs.Darwin.Stage1.Coreutils
public import Nixpkgs.Darwin.Stage1.Libraries
public import Nixpkgs.Darwin.Stage1.OpenSSL
public import Nixpkgs.Darwin.Stage1.Perl
public import Nixpkgs.Darwin.Stage1.Tools

open Nix
namespace Nixpkgs.Darwin.Stage1

public def targets : List String := [
  "zlib", "libpng", "gnum4", "xz", "pkgconf-lite", "libiconvReal", "coreutils",
  "gnused", "perl", "findutils", "file", "openssl", "bashNonInteractive", "pcre2", "lzip", "ed",
  "unifdef", "tzdata", "gettext", "libtool", "texinfo", "autoconf", "automake",
  "autoreconfHook", "bzip2", "libffi"]

public def versionCheck (e : BuildEnv) (files : Files) (dir : TemplateString) (core : Ref) :=
  e.setupHook "version-check-hook" files.versionCheck
    [("envCommand", pkg!"{core}/bin/env"), ("storeDir", dir)]

public section
open Define

/-- The minimal Perl breaks the cycle through libxcrypt. -/
def perlPackages (c : Context) (zlib : Ref) : Define Ref := do
  let src ← named "perlSource" (Archive.perl.fetch c.fetchEnv)
  let minimal ← named "perlMinimal" (c.perl src zlib none)
  let crypt ← named "libxcrypt" (c.libxcrypt minimal)
  named "perl" (c.perl src zlib (some crypt))

def autoreconf (e : BuildEnv) (f : Files) (ac am intl lt : Ref) : Define Ref :=
  named "autoreconfHook" (e.setupHook "autoreconf-hook" f.autoreconfHook [] [ac, am, intl, lt])

def binaryWrapper (e : BuildEnv) (c : Context) (die : Ref) : Define Ref :=
  named "makeBinaryWrapper" (e.setupHook "make-binary-wrapper-hook" c.files.binaryWrapper
    [("cc", pkg!"{c.host.cc}/bin/cc ")] [die])

/-- References consumed by the native tools. No stage has to run to obtain them. -/
structure Tools where
  env : Ref
  bash : Ref
  file : Ref
  update : Ref
  pcre : Ref
  core : Ref
  zlib : Ref
  bison : Ref
  pkgconf : Ref
  autoconf : Ref
  automake : Ref
  libtool : Ref
  m4 : Ref
  perl : Ref
  texinfo : Ref
  ac : Ref
  die : Ref
  binary : Ref
  bzip2Source : Ref
  bzip2 : Ref
  xz : Ref
  ffi : Ref
  openssl : Ref
  tz : Ref
  find : Ref
  ed : Ref
  lzip : Ref
  intl : Ref
  png : Ref
  unifdef : Ref
  gnused : Ref

def defineAt (c : Context) (dir : TemplateString) : Define Tools := do
  let b := c.boot
  let env ← named "stdenvNoCC" (environment c.src b.tools "bootstrap-stage1-stdenv-darwin-no-cc"
    (some b.toolchain) true)
  let e : BuildEnv := ⟨c.src, c.host.bash, env⟩
  let config ← named "gnu-config" (c.env.gnuConfig b.guess b.sub)
  let update ← named "updateAutotoolsGnuConfigScriptsHook" (e.updateConfig config)
  let die ← named "dieHook" (e.setupHook "die-hook" c.src.die)
  let binary ← binaryWrapper e c die
  let m4 ← named "gnum4" c.gnum4
  let pkgconf ← named "pkgconf-lite" c.pkgconf
  let xz ← named "xz" c.xz
  let zlib ← named "zlib" c.zlib
  let png ← named "libpng" (c.libpng zlib)
  let iconv ← named "libiconvReal" (c.libiconv update)
  let gmp ← named "gmp" (c.gmp m4)
  let perl ← perlPackages c zlib
  let bison ← named "bison" (c.bison m4 perl)
  let gnused ← named "gnused" (c.gnused update perl)
  let core ← named "coreutils" (c.coreutils gmp perl xz)
  let find ← named "findutils" (c.findutils update core)
  let openssl ← named "openssl" (c.openssl binary perl core)
  let check ← named "versionCheckHook" (versionCheck e c.files dir core)
  let file ← named "file" (c.file update check zlib)
  let bash ← named "bashNonInteractive" (c.bash update bison)
  let pcre ← named "pcre2" (c.pcre2 update)
  let lzip ← named "lzip" c.lzip
  let ed ← named "ed" (c.ed lzip bash)
  let unifdef ← named "unifdef" c.unifdef
  let tz ← named "tzdata" (c.tzdata bash)
  let intl ← named "gettext" (c.gettext update bash iconv)
  let libtool ← named "libtool" (c.libtool update m4 file bash)
  let texinfo ← named "texinfo" (c.texinfo update bash intl perl)
  let autoconf ← named "autoconf" (c.autoconf m4 perl texinfo)
  let automake ← named "automake" (c.automake update autoconf perl)
  let ac ← autoreconf e c.files autoconf automake intl libtool
  let bz ← named "bzip2Source" c.bzip2Source
  let bzip2 ← named "bzip2" (c.bzip2 bz ac)
  let ffi ← named "libffi" (c.libffi ac texinfo)
  return {
    env := env, bash, file, update, pcre, core, zlib, bison, pkgconf, autoconf, automake, libtool,
    m4, perl, texinfo, ac, die, binary, bzip2Source := bz, bzip2, xz, ffi, openssl, tz, find, ed, lzip, intl, png,
    unifdef, gnused }

def define (c : Context) (dir : StoreDir) : Define Tools := defineAt c dir.path

/-- The standalone collection binds the initial toolchain to existing outputs. -/
def packages (dir : StoreDir) (src : Sources) (files : Files) (b : Bootstrap)
    (extend : Context → Tools → Define Unit := fun _ _ => pure ()) : PackageSet :=
  let c : Context := {src, files, boot := b}
  let (_, defs) := (do extend c (← define c dir) : Define Unit).run {}
  .ofDefinitions dir {system, shell := nix!"{b.tools}/bin/bash", stdenv := b.stage1} defs

end
end Nixpkgs.Darwin.Stage1
