# Use the same pinned Nixpkgs source as the Lean workload. The other two
# flakes use their own build inputs. Brix publishes its Darwin build via overlay.
{ source }:
let
  brix = builtins.getFlake "github:j-baker/brix/9d36409d713b3ffdbe6ff957e8b74f0ec5c5e487";
  iets = builtins.getFlake "github:numtide/iets/7a2de43a07df79a7b7763826710e6c68b23dbb24";
  fix = builtins.getFlake "github:psyclyx/fix/9fac57a59dc4529fc6d95e6e88c6e440cbf58762";
  system = "aarch64-darwin";
  pkgs = import (builtins.toPath source) {
    inherit system;
    config = {};
    overlays = [ brix.overlays.default ];
  };
  tools = {
    nix = "${pkgs.nix}/bin/nix-instantiate";
    lix = "${pkgs.lix}/bin/nix-instantiate";
    iets = "${iets.packages.${system}.default}/bin/iets";
    fix = "${fix.packages.${system}.default}/bin/fix";
    brix = "${pkgs.brix}/bin/brix";
  };
in
pkgs.writeShellScript "run-bootstrap-benchmark" ''
  driver=compare.py
  if [ "$1" = "--synthetic" ]; then
    driver=synthetic.py
    shift
  fi
  exec ${pkgs.python3}/bin/python3 -B Nix/bench/"$driver" \
    '${builtins.toJSON tools}' "${source}" "$@"
''
