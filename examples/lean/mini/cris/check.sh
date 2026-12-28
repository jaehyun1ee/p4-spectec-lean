#!/bin/sh
# Builds the example's trees over `itreeS` of CRIS, walks them, and checks
# the proofs about them.
#
# usage: examples/lean/mini/cris/check.sh DIR
# DIR holds a copy of the `itreeS`, `Paco`, `Iris` and `CRIS` directories
# of CRIS-lean, with Mathlib fetched (`lake exe cache get` in DIR/itreeS)
# and DIR/CRIS/.lake/packages linked to DIR/itreeS/.lake/packages.
# The build writes under DIR, so DIR must be a copy.
set -eu
dir=$(cd "$1" && pwd)
cd "$(dirname "$0")"
ln -sfn "$dir/itreeS" itreeS
ln -sfn "$dir/Paco" Paco
ln -sfn "$dir/Iris" Iris
ln -sfn "$dir/CRIS" CRIS
lake build
lake env lean MiniTreeRun.lean
lake env lean MiniCrisRun.lean
echo "all trees agree"
lake env lean MiniProofRun.lean
echo "all proofs check"
