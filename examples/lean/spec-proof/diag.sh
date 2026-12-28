#!/bin/sh
# Prints, for every definition, the branches the totality tactic cannot
# close when every other definition is assumed not to fail.
#
# usage: diag.sh SPEC_DIR OUT_DIR
set -eu
spec=$1
out=$2
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out/SpecProof/P4" "$out/logs"
cp "$here/SpecProof/Tree.lean" "$here/SpecProof/Sat.lean" "$out/SpecProof/"
cp "$here/SpecProof/P4/Body.lean" "$out/SpecProof/P4/"
cp "$here/lakefile.toml" "$here/lean-toolchain" "$out/"
for d in itreeS Paco Iris CRIS Spec; do ln -sfn "$(readlink "$here/$d")" "$out/$d"; done
cd "$out"
python3 "$here/sweep.py" "$spec" SpecProof/P4 "${3:-all}"
sed -i 's/^  total_body$/  total_diag/' SpecProof/P4/Total/*.lean
lake build SpecProof.P4.Post >/dev/null 2>&1
ls SpecProof/P4/Total/*.lean | xargs -P 20 -I{} sh -c \
  'timeout 3600 lake env lean {} > logs/$(basename {} .lean).log 2>&1 || true'
