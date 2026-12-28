#!/bin/sh
# Runs the totality sweep to its fixed point.
#
# usage: sweep.sh SPEC_DIR [HostOk|HostAnswers]
# Starts with every definition as a candidate, tries each theorem, drops
# the candidates whose theorem fails, and repeats until none fails. The
# candidates that are left are written to `total.txt`. `local.txt` lists
# the definitions that fail in the first round, where every other
# definition is still assumed not to fail: those can fail on their own.
set -eu
spec=$1
host=${2:-HostOk}
cd "$(dirname "$0")"
cand=all
round=0
while :; do
  python3 sweep.py "$spec" SpecProof/P4 "$cand" "$host"
  # `total_diag` prints each branch it cannot close and goes on, so one
  # failing theorem does not hide the ones after it
  sed -i 's/^  total_body$/  total_diag/' SpecProof/P4/Total/*.lean
  lake build SpecProof.P4.Post >/dev/null 2>&1
  mkdir -p .sweep
  ls SpecProof/P4/Total/*.lean | xargs -P 20 -I{} sh -c \
    'timeout 3600 lake env lean {} > .sweep/$(basename {} .lean).log 2>&1; echo $? > .sweep/$(basename {} .lean).code'
  python3 - "$round" <<'PY'
import json, re, sys
index = json.load(open('SpecProof/P4/Total/index.json'))
kept, failed = [], []
for m, spans in index.items():
    log = open(f'.sweep/{m}.log').read()
    lines = {int(x) for x in re.findall(r'\.lean:(\d+):\d+: error', log)}
    open_ = {'Exec.' + x for x in re.findall(r'^LEAF SpecProof\.P4\.total_(\S+) ', log, re.M)}
    crashed = open(f'.sweep/{m}.code').read().strip() not in ('0', '1')
    for start, end, name in spans:
        bad = crashed or name in open_ or any(start <= l <= end for l in lines)
        (failed if bad else kept).append(name)
open('total.txt', 'w').write('\n'.join(kept) + '\n')
print('round', sys.argv[1], 'kept', len(kept), 'failed', len(failed), flush=True)
if sys.argv[1] == '0':
    open('local.txt', 'w').write('\n'.join(failed) + '\n')
open('.sweep/failed', 'w').write(str(len(failed)))
PY
  [ "$(cat .sweep/failed)" = 0 ] && break
  cand=total.txt
  round=$((round + 1))
done
