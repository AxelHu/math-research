"""Rebuild MovingExceptions using only the dependencies of a pinned Lean project."""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time


def output(path, *cmd):
    return subprocess.check_output(cmd, cwd=path, text=True).strip()


def report(*args):
    print(*args, flush=True)


def main():
    paper = Path(__file__).resolve().parent
    root = paper.parents[1]
    library = root / "formal"
    name = "MovingExceptions"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dependencies", type=Path, default=root,
                        help="Existing Lake project with Lean 4.29.0 and mathlib v4.29.0")
    parser.add_argument("--out", type=Path, required=True,
                        help="New output directory. Existing directories are never overwritten")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    dep = args.dependencies.resolve()
    out = args.out.resolve()
    version = "leanprover/lean4:v4.29.0"
    if (dep / "lean-toolchain").read_text().strip() != version:
        raise ValueError("Wrong Lean toolchain")
    manifest = json.loads((dep / "lake-manifest.json").read_text())
    pins = {p["name"]: p["rev"] for p in manifest["packages"] if p["type"] == "git"}
    if pins["mathlib"] != "8a178386ffc0f5fef0b77738bb5449d50efeea95":
        raise ValueError("Unexpected mathlib revision")
    packages = {"mathlib", "batteries", "Qq", "aesop", "proofwidgets", "importGraph",
                "LeanSearchClient", "plausible", "Cli"}
    paths = []
    records = []
    for pkg in sorted(packages):
        checkout = (dep / manifest["packagesDir"] / pkg).resolve()
        rev = output(checkout, "git", "rev-parse", "HEAD")
        if rev != pins[pkg]:
            raise ValueError(f"Dependency mismatch for {pkg}")
        obj = checkout / ".lake/build/lib/lean"
        if pkg == "mathlib" and not obj.is_dir():
            raise FileNotFoundError(obj)
        paths.append(str(obj))
        records.append(f"{pkg}\t{rev}\n")
    report(output(dep, "lean", "--version"), len(paths), "locked dependencies")
    sources = {name: library / f"{name}.lean"}
    for file in (library / name).rglob("*.lean"):
        sources[".".join(file.relative_to(library).with_suffix("").parts)] = file
    dependencies = {}
    for key, file in sources.items():
        imports = re.findall(r"^import\s+([\w.]+)", file.read_text(), re.MULTILINE)
        dependencies[key] = {s for s in imports if s.startswith(name + ".")}
        if not dependencies[key] <= sources.keys():
            raise ValueError(f"Unresolved import in {key}")
    reachable = set()

    def visit(key):
        if key in reachable:
            return
        reachable.add(key)
        for dep_name in dependencies[key]:
            visit(dep_name)

    visit(name)
    if reachable != sources.keys():
        raise ValueError(f"Unreachable files: {sources.keys() - reachable}")
    out.mkdir(parents=True, exist_ok=False)
    (out / "logs").mkdir()
    (out / "dependencies.tsv").write_text("package\trevision\n" + "".join(records))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *paths]), LEAN_NUM_THREADS="1",
               ELAN_TOOLCHAIN=version)
    all_files = [*sources.values(), paper / "Audit.lean", paper / "Statement.lean"]

    def digest():
        return "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root)}\n"
                       for p in sorted(all_files))

    before = digest()
    (out / "sources.sha256").write_text(before)
    started = time.monotonic()
    lean = ["lean", "-j1", "-t0", "-DwarningAsError=true"]

    def run_step(label, cmd):
        log = out / "logs" / (label + ".log")
        with log.open("wb") as f:
            status = subprocess.run(cmd, cwd=library, env=env, stdout=f, stderr=subprocess.STDOUT)
        if status.returncode:
            raise RuntimeError(f"{label} failed\n{log.read_text(errors='replace')[-2000:]}")
        if label in {"Audit", "Statement"}:
            receipt = log.read_text()
            if "sorryAx" in receipt:
                raise RuntimeError(f"{label} depends on sorryAx")
            if label == "Audit":
                expected = f"AXIOM_AUDIT_PASS {len(sources)} modules"
                report(next(line for line in receipt.splitlines() if expected in line))
        report("PASS", label, round(time.monotonic() - started), "s")

    def compile_source(key):
        rel = sources[key].relative_to(library)
        obj = out / rel.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run_step(key, [*lean, "-o", str(obj), str(rel)])

    order = TopologicalSorter(dependencies)
    order.prepare()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        queue = {}
        while order.is_active():
            for key in order.get_ready():
                queue[pool.submit(compile_source, key)] = key
            for future in wait(queue, return_when=FIRST_COMPLETED).done:
                future.result()
                order.done(queue.pop(future))
    for label in ["Statement", "Audit"]:
        run_step(label, [*lean, str(paper / (label + ".lean"))])
    run_step("replay", ["leanchecker", "-v", name])
    run_step("fresh", ["leanchecker", "-v", "--fresh", name])
    if digest() != before:
        raise RuntimeError("Sources changed during the run")
    report("VERIFIED", len(sources), "modules", sha256(before.encode()).hexdigest())


if __name__ == "__main__":
    main()
