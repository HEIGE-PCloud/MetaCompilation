let
  pkgs = import <nixpkgs> {
    system = "aarch64-darwin";
    config = {};
    overlays = [];
  };
  find = env:
    if env.name == "bootstrap-stage1-stdenv-darwin"
    then env.drvPath
    else find env.__bootPackages.stdenv;
in find pkgs.stdenv
