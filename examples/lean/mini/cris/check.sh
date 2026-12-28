#!/bin/sh
# Builds the example's trees over `itreeS` of CRIS and walks them.
#
# usage: examples/lean/mini/cris/check.sh DIR
# DIR holds a copy of the `itreeS` and `Paco` directories of CRIS-lean,
# with Mathlib fetched (`lake exe cache get` in DIR/itreeS).
# The build writes under DIR/itreeS/.lake, so DIR must be a copy.
set -eu
dir=$(cd "$1" && pwd)
cd "$(dirname "$0")"
ln -sfn "$dir/itreeS" itreeS
ln -sfn "$dir/Paco" Paco
lake build
lake env lean MiniTreeRun.lean
echo "all trees agree"
