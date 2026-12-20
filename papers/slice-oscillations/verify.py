"""Verify Preprint 194 from the repository root with Python 3.10 or newer."""

from argparse import ArgumentParser
from graphlib import TopologicalSorter
from pathlib import Path
import os
import re
import subprocess
import sys


PAPER = Path(__file__).resolve().parent
ROOT = PAPER.parents[1]
FORMAL = ROOT / "formal"
NAME = "SliceOscillations"


def modules():
    """Return the whole project family in prerequisite order."""
    files = [FORMAL / f"{NAME}.lean", *sorted((FORMAL / NAME).rglob("*.lean"))]
    pattern = re.compile(r"^(?:public +)?import +(SliceOscillations(?:\.\w+)*)\b", re.M)
    graph = {}
    for path in files:
        module = ".".join(path.relative_to(FORMAL).with_suffix("").parts)
        graph[module] = pattern.findall(path.read_text(encoding="utf8"))

    pending = [NAME]
    seen = set()
    while pending:
        current = pending.pop()
        if current not in graph:
            raise SystemExit(f"Missing source for {current}")
        if current not in seen:
            seen.add(current)
            pending.extend(graph[current])

    if absent := sorted(graph.keys() - seen):
        raise SystemExit(f"Unreachable from {NAME}: {absent}")
    order = list(TopologicalSorter(graph).static_order())
    if len(order) != 335 or order[-1] != NAME:
        raise SystemExit(f"Unexpected import closure of {len(order)} modules")
    return order


def readers():
    chapters = [PAPER, *sorted(path.parent for path in PAPER.rglob("Statement.lean")
                              if path.parent != PAPER)]
    files = []
    for folder in chapters:
        for name in ["README.md", "paper.tex", "paper.pdf", "Statement.lean", "Audit.lean"]:
            if not (folder / name).is_file():
                raise SystemExit(f"Missing {folder / name}")
        files.append(folder / "Statement.lean")
        if folder == PAPER:
            files.append(folder / "RecoveryStatement.lean")
        files.append(folder / "Audit.lean")
    if len(chapters) != 14 or not all(path.is_file() for path in files):
        raise SystemExit("Expected 15 reader statements and 14 audits")
    return files


def finite():
    scripts = [
        "averages/upper.py",
        "averages/finite.py",
        "transfer/finite.py",
        "distribution/finite.py",
        "distribution/spectrum/finite.py",
        "strips/verify_strips.py",
        "certified/verify_certificate.py",
        "distribution/scalars/verify_residuals.py",
        "distribution/weyl/verify_windows.py",
        "distribution/entropy/verify_words.py",
    ]
    for script in scripts:
        path = PAPER / script
        print(f"Checking {script}", flush=True)
        command = [sys.executable, "-B", path.name]
        if path.stem == "verify_certificate":
            data = FORMAL / NAME / "Certified" / "Data.lean"
            subprocess.run([*command, "--check", str(data)], cwd=path.parent, check=True)
            command.append("--emit")
            target = data
        elif path.stem in {"upper", "finite"}:
            target = path.with_suffix(".txt")
        else:
            subprocess.run(command, cwd=path.parent, check=True)
            continue
        output = subprocess.check_output(command, cwd=path.parent)
        if output.replace(b"\r\n", b"\n") != target.read_bytes().replace(b"\r\n", b"\n"):
            raise SystemExit(f"Discrepancy in {target.relative_to(ROOT)}")
    print(f"Passed {len(scripts)} finite checks")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["sources", "finite", "readers", "replay"])
    args = parser.parse_args()
    order = modules()
    files = readers()
    print(f"{len(order)} reachable modules and {len(files)} Lean reader files", flush=True)
    if args.action == "finite":
        finite()
    elif args.action == "readers":
        for path in files:
            source = str(path.relative_to(ROOT))
            print(f"Checking {source}", flush=True)
            subprocess.run(["lean", "-j1", "-t0", "-DwarningAsError=true", source],
                           cwd=ROOT, check=True)
    elif args.action == "replay":
        # Lean 4.29 expands a namespace target to all matching object files.
        # One scan suffices. Compare the actual replay with the source tree.
        result = subprocess.run(["leanchecker", "-v", NAME], cwd=ROOT,
                                env=dict(os.environ, LEAN_NUM_THREADS="1"),
                                stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="")
        result.check_returncode()
        names = re.findall(r"^replaying ([\w.]+)$", result.stdout, re.M)
        missing = sorted(set(order) - set(names))
        extra = sorted(set(names) - set(order))
        if missing or extra or len(names) != len(order):
            raise SystemExit(f"Replay mismatch: {missing=}, {extra=}, count={len(names)}")
        print(f"Replayed {len(names)} modules")


if __name__ == "__main__":
    main()
