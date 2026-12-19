(import <nixpkgs> {
  system = "aarch64-darwin";
  config = {};
  overlays = [];
}).stdenv.drvPath
