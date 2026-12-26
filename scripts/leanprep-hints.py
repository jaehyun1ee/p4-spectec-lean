#!/usr/bin/env python3
"""Writes a first set of target hints into the specification.

Seeds each definition by its folder, then asks pass 0 which
references disagree and adds the missing hint until none do.
A definition nothing reaches gets both hints,
and one marked `hint(entry)` gets none.
The result is a starting point to correct by hand:

    python3 scripts/leanprep-hints.py
"""
import glob
import os
import re
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TOOL = os.path.join(ROOT, "p4spectec/target/release/p4spectec")
# Folders whose definitions state typing, and those that run a program
PROP = range(10, 15)
ITREE = range(15, 26)
HEAD = re.compile(r"^(?:tbl )?(?:dec \$|relation )([A-Za-z0-9_'-]+)")
OLD = re.compile(r" hint\((?:prop|itree)\)")
ENTRY = "hint(entry)"
MISSING = re.compile(r"(\S+) has hint\((\w+)\) but refers to (\S+), which lacks it")


def read(path):
    """Returns a file's lines without earlier target hints."""
    with open(path) as file:
        return OLD.sub("", file.read()).splitlines(keepends=True)


def write(path, targets, entries):
    """Rewrites a file with the hints of `targets` on each declaration.

    The hints go at the end of the declaration's last line,
    so no later line moves and reported positions stay the same.
    """
    lines = read(path)
    module = next(line.split()[1] for line in lines if line.startswith("mod "))
    out = []
    idx = 0
    while idx < len(lines):
        out.append(lines[idx])
        match = HEAD.match(lines[idx])
        head = len(out) - 1
        idx += 1
        if not match:
            continue
        # Keep the indented rest of the declaration before the new hints
        while idx < len(lines) and lines[idx].startswith((" ", "\t")) and lines[idx].strip():
            out.append(lines[idx])
            idx += 1
        hints = targets.setdefault(f"{module}#{match.group(1)}", set())
        # Leave an entry point alone, which takes no target
        if ENTRY in "".join(out[head:]):
            hints.clear()
            entries.add(f"{module}#{match.group(1)}")
        elif hints:
            text = "".join(f" hint({hint})" for hint in sorted(hints, reverse=True))
            code, mark, comment = out[-1].rstrip("\n").partition(";;")
            out[-1] = code.rstrip() + text + (" " + mark + comment if mark else "") + "\n"
    with open(path, "w") as file:
        file.writelines(out)


def check():
    """Runs pass 0 and returns the lines it reports."""
    env = dict(os.environ, P4SPECTEC_AL_CHECK="1")
    run = subprocess.run([TOOL, "algo", os.path.join(ROOT, "spec")], env=env, capture_output=True, text=True)
    return [line for line in run.stderr.splitlines() if line.startswith("[leanprep]")]


def main():
    paths = sorted(glob.glob(os.path.join(ROOT, "spec/*/*.spectec")))
    targets = {}
    seeds = {}
    entries = set()
    # Seed each declaration by the number of its folder
    for path in paths:
        number = int(os.path.basename(os.path.dirname(path))[:2])
        lines = read(path)
        module = next(line.split()[1] for line in lines if line.startswith("mod "))
        for line in lines:
            match = HEAD.match(line)
            if match:
                seed = {"prop"} if number in PROP else {"itree"} if number in ITREE else set()
                seeds[f"{module}#{match.group(1)}"] = seed
    targets.update({text: set(seed) for text, seed in seeds.items()})
    # Add the hint each disagreeing reference lacks until pass 0 agrees
    while True:
        for path in paths:
            write(path, targets, entries)
        missing = [MISSING.search(line) for line in check()]
        missing = [match for match in missing if match]
        for match in missing:
            targets[match.group(3)].add(match.group(2))
        if missing:
            continue
        # Give both hints to a definition nothing reaches, then check again
        empty = [hints for text, hints in targets.items() if not hints and text not in entries]
        if not empty:
            break
        for hints in empty:
            hints.update({"prop", "itree"})
    print("\n".join(check()[:6]))


if __name__ == "__main__":
    main()
