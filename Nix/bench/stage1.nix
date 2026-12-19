names:
let
  pkgs = import <nixpkgs> {
    system = "aarch64-darwin";
    config = {};
    overlays = [];
  };
  find = p:
    if p.stdenv.name == "bootstrap-stage1-stdenv-darwin"
    then p
    else find p.stdenv.__bootPackages;
  stage1 = find pkgs;
in builtins.concatStringsSep "," (map (name: (builtins.getAttr name stage1).drvPath) names)
