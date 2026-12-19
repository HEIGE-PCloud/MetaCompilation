names:
let
  pkgs = import <nixpkgs> {
    system = "aarch64-darwin";
    config = {};
    overlays = [];
  };
in builtins.concatStringsSep "," (map (name: (builtins.getAttr name pkgs).drvPath) names)
