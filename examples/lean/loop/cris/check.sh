#!/bin/sh
# Builds the trees of the small language over `itreeS` of CRIS and checks
# the soundness proof about them.
#
# usage: examples/lean/loop/cris/check.sh DIR
# DIR is as for examples/lean/mini/cris/check.sh: a copy of the `itreeS`,
# `Paco`, `Iris` and `CRIS` directories of CRIS-lean, with Mathlib fetched.
set -eu
dir=$(cd "$1" && pwd)
cd "$(dirname "$0")"
ln -sfn "$dir/itreeS" itreeS
ln -sfn "$dir/Paco" Paco
ln -sfn "$dir/Iris" Iris
ln -sfn "$dir/CRIS" CRIS
lake build
lake env lean LoopProofRun.lean
echo "all proofs check"
