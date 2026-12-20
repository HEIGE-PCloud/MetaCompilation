#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
lake build bootstrapBench
for arg do
  if [ "$arg" = "--specialized" ]; then
    if [ "${1:-}" = "--synthetic" ]; then
      lake build specializedSynthetic
    else
      lake build specialized
    fi
  fi
done
if [ "${1:-}" = "--synthetic" ]; then
  lake build syntheticBench
fi
source_root=$(.lake/build/bin/bootstrapBench --source)
runner=$(nix build --no-link --print-out-paths -f Nix/bench/tools.nix --argstr source "$source_root")
exec "$runner" "$@"
