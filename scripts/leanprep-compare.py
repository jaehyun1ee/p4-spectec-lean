#!/usr/bin/env python3
"""Compares AL corpus logs with the baseline saved under logs/baseline.

Each log line is `status,path...,seconds`; the seconds are ignored.
Prints per-log counts and every case whose status differs.
"""
import pathlib
import sys

root = pathlib.Path(__file__).resolve().parent.parent
base_dir = root / "logs" / "baseline"


def load(path):
    cases = {}
    for line in path.read_text().splitlines():
        fields = line.split(",")
        cases[",".join(fields[1:-1])] = fields[0]
    return cases


same = diff = 0
for base_path in sorted(base_dir.glob("*-al.log")):
    path = root / "logs" / base_path.name
    base = load(base_path)
    if not path.exists():
        print(f"{base_path.name}: missing")
        diff += len(base)
        continue
    cases = load(path)
    counts = {}
    for status in base.values():
        counts[status] = counts.get(status, 0) + 1
    changed = [
        (case, status, cases.get(case, "missing"))
        for case, status in base.items()
        if cases.get(case) != status
    ]
    changed += [(case, "missing", status) for case, status in cases.items() if case not in base]
    same += len(base) - len([c for c in changed if c[1] != "missing"])
    diff += len(changed)
    print(f"{base_path.name}: baseline {counts}, differing {len(changed)}")
    for case, status_base, status in changed:
        print(f"  {status_base} -> {status}: {case}")
print(f"total: same {same}, differing {diff}")
sys.exit(1 if diff else 0)
