#!/bin/sh
# Checks the proofs about the P4 specification.
#
# usage: examples/lean/spec-proof/check.sh CRIS_DIR SPEC_DIR
# CRIS_DIR is as for examples/lean/mini/cris/check.sh. SPEC_DIR is the
# output of `bin/p4spectec lean spec -o SPEC_DIR`, built with `lake build`.
# The theorems of the definitions listed in `total.txt` are written again
# from SPEC_DIR and checked; `sweep.sh` is what finds that list.
set -eu
cris=$(cd "$1" && pwd)
spec=$(cd "$2" && pwd)
cd "$(dirname "$0")"
ln -sfn "$cris/itreeS" itreeS
ln -sfn "$cris/Paco" Paco
ln -sfn "$cris/Iris" Iris
ln -sfn "$cris/CRIS" CRIS
ln -sfn "$spec" Spec
python3 sweep.py "$spec" SpecProof/P4 total.txt
lake build
lake env lean SpecProofRun.lean
echo "all proofs check"
