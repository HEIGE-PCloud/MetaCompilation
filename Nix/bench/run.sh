#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
lake build bootstrapBench
source_root=$(.lake/build/bin/bootstrapBench --source)
runner=$(nix build --no-link --print-out-paths -f Nix/bench/tools.nix --argstr source "$source_root")
exec "$runner" "$@"
