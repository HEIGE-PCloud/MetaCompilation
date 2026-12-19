# Specialize a trusted, pinned Nixpkgs source tree. Only the offline translator
# uses this expression. Observe the arguments *before* derivationStrict.
{ source }:
let
  b = builtins;
  emit = kind: value: result: b.trace ("mc-" + kind + " " + b.toJSON value) result;
  derive = args:
    let
      d = b.derivation args;
      attrs = if args.__ignoreNulls or false then
        removeAttrs args (b.filter (k: args.${k} == null) (b.attrNames args))
      else args;
      names = args.outputs or [ "out" ];
      record = {
        drv = d.drvPath;
        paths = b.listToAttrs (map (n: { name = n; value = d.${n}.outPath; }) names);
        inherit attrs;
        context = b.getContext (b.toJSON attrs);
        sri = if attrs ? outputHash then b.convertHash {
          hash = attrs.outputHash;
          hashAlgo = if (attrs.outputHashAlgo or "") == "" then "sha256" else attrs.outputHashAlgo;
          toHashFormat = "sri";
        } else null;
      };
      # Forcing the arguments at construction time would break Nixpkgs'
      # fixed point. Observe each call only when a path is demanded.
      traced = emit "drv" record d;
      wrap = x: x // { drvPath = traced.drvPath; outPath = b.seq traced x.outPath; };
    in (wrap d) // b.listToAttrs (map (n: { name = n; value = wrap d.${n}; }) names);
  scope = {
    import = b.scopedImport scope;
    derivation = derive;
    builtins = b // {
      inherit (scope) import derivation;
      toFile = name: text:
        let path = b.toFile name text;
        in emit "text" { inherit name text path; } path;
    };
  };
  pkgs = scope.import (b.toPath source) { system = "aarch64-darwin"; config = {}; overlays = []; };
  find = p: if p.stdenv.name == "bootstrap-stage1-stdenv-darwin"
    then p else find p.stdenv.__bootPackages;
  stage1 = find pkgs;
  targets = [ "stdenv" "git" "python3" "nix" "go" "cargo" ];
in {
  store = b.storeDir;
  roots = b.listToAttrs (map (name: { inherit name; value = pkgs.${name}.drvPath; }) targets);
  shell = pkgs.stdenv.shell;
  stage0 = stage1.stdenv.drvPath;
  stage1 = map (n: stage1.${n}.drvPath) [
    "zlib" "libpng" "gnum4" "xz" "pkgconf-lite" "libiconvReal" "coreutils"
    "gnused" "perl" "findutils" "file" "openssl" "bashNonInteractive"
  ];
}
