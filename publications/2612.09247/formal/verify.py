#!/usr/bin/env python3
"""Rebuild the fixed libraries, reader statements and this manuscript's Lean additions.

Run under Linux with Lean 4.29.0 in PATH. The repository is only read.
All local outputs stay beside the manuscript. No dependency is fetched.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import time

ROOT = Path(__file__).resolve().parent.parent
FORMAL = ROOT / "formal"
WORK = ROOT / ".work"
SRC = WORK / "lean-src"
LIB = WORK / "lean-lib"
EVIDENCE = ROOT / "verification"
REV = "718c7450b1c71325da75f55ed386fa8d35541c4d"
PAPERS = {"Staircase": "staircase", "PowerCrust": "analytic-craters",
          "SparseMarkers": "sparse-markers"}
FLAGS = ["lean", "-j1", "-t0", "-DwarningAsError=true"]
READERS = "LowdimSources"
CURRENT = "IsolatedClusters"


def git(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "--no-optional-locks", "-C", str(repo), *args])


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def module_name(path: Path) -> str:
    return ".".join(path.with_suffix("").parts)


def save(rel: str, text: str) -> None:
    (EVIDENCE / rel).write_text(text, encoding="utf-8")


def environment(repo: Path) -> None:
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.29.0," not in version:
        raise RuntimeError("Need Lean 4.29.0")
    manifest = json.loads(git(repo, "show", f"{REV}:lake-manifest.json"))
    # Resolve standard and cached modules on the Linux side before
    # querying the manuscript's Windows-mounted output directory.
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    paths = [str(Path(prefix) / "lib" / "lean")]
    lines = [version, f"Commit {REV}", "Tree " +
             git(repo, "rev-parse", f"{REV}^{{tree}}").decode().strip()]
    for pkg in manifest["packages"]:
        path = repo / ".lake" / "packages" / pkg["name"]
        actual = git(path, "rev-parse", "HEAD").decode().strip()
        if actual != pkg["rev"]:
            raise RuntimeError(f"Wrong cached version for {pkg['name']}")
        lines.append(f"{pkg['name']} {actual}")
        cached = path / ".lake" / "build" / "lib" / "lean"
        if cached.exists():
            paths.append(str(cached))
    paths.append(str(LIB))
    os.environ["LEAN_PATH"] = os.pathsep.join(paths)
    os.environ["LEAN_NUM_THREADS"] = "1"
    os.environ["TMPDIR"] = str(WORK / "tmp")
    save("versions.txt", "\n".join(lines) + "\n")


def sources(repo: Path, install: bool) -> tuple[dict[str, Path], list[Path]]:
    targets = [f"formal/{lib}{suffix}" for lib in PAPERS for suffix in (".lean", "/")]
    targets += [f"papers/{slug}/" for slug in PAPERS.values()]
    archive = git(repo, "archive", "--format=tar", REV, *targets)
    modules, tests = {}, []
    rows = ["sha256\tgit_path\tmodule_or_test"]
    with tarfile.open(fileobj=io.BytesIO(archive)) as snapshot:
        for member in snapshot:
            if not member.isfile() or not member.name.endswith(".lean"):
                continue
            name = Path(member.name)
            data = snapshot.extractfile(member).read()
            if name.parts[0] == "formal":
                local = name.relative_to("formal")
            else:
                label = next(lib for lib, slug in PAPERS.items() if name.parts[1] == slug)
                if name.name == "Statement.lean":
                    local = Path(READERS) / f"{label}.lean"
                else:
                    local = Path("Checks") / label / name.name
            output = SRC / local
            if install:
                output.parent.mkdir(exist_ok=True, parents=True)
                output.write_bytes(data)
            if output.read_bytes() != data:
                raise RuntimeError(f"Modified source {name}")
            if local.parts[0] == "Checks":
                tests.append(local)
            else:
                modules[module_name(local)] = local
            rows.append(f"{digest(data)}\t{name}\t{local}")
    if len(tests) != 4 or len(modules) != 48:
        raise RuntimeError("Incomplete snapshot")
    save("fixed-sources.tsv", "\n".join(rows) + "\n")
    return modules, tests


def additions() -> dict[str, Path]:
    paths = sorted((FORMAL / CURRENT).glob("*.lean")) + [FORMAL / f"{CURRENT}.lean"]
    result = {module_name(p.relative_to(FORMAL)): p.relative_to(FORMAL) for p in paths}
    return result


def order(modules: dict[str, Path], source: Path) -> list[str]:
    ordered = []
    visiting = set()

    def visit(m: str) -> None:
        if m in ordered:
            return
        if m in visiting:
            raise RuntimeError(f"Import cycle at {m}")
        visiting.add(m)
        body = (source / modules[m]).read_text(encoding="utf-8")
        for dep in re.findall(r"^import\s+([\w.]+)", body, re.MULTILINE):
            if dep in modules:
                visit(dep)
        visiting.remove(m)
        ordered.append(m)
    for name in modules:
        visit(name)
    return ordered


def run(cmd: list[str], cwd: Path, log: Path) -> float:
    start = time.monotonic()
    with log.open("w", encoding="utf-8") as out:
        proc = subprocess.run(cmd, cwd=cwd, stdout=out, stderr=subprocess.STDOUT)
    elapsed = time.monotonic() - start
    if proc.returncode:
        print(log.read_text(encoding="utf-8")[-4800:], flush=True)
        raise RuntimeError(f"{cmd} failed with status {proc.returncode}")
    return elapsed


def build(modules: dict[str, Path], src: Path, label: str, tests: list[Path]) -> None:
    rows = ["module_or_check\tseconds\tresult"]
    logs = WORK / "logs"
    for m in order(modules, src):
        local = modules[m]
        obj = LIB / local.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        log = logs / f"{m}.log"
        elapsed = run(FLAGS + ["-o", str(obj), str(local)], src, log)
        if local.parts[0] == READERS:
            save(m + ".log", log.read_text())
        rows.append(f"{m}\t{elapsed:.2f}\tOK")
        print(rows[-1], flush=True)
    for test in tests:
        name = module_name(test)
        elapsed = run(FLAGS + [str(test)], src, EVIDENCE / f"{name}.log")
        rows.append(f"{name}\t{elapsed:.2f}\tOK")
        print(rows[-1], flush=True)
    save(f"build-{label}.tsv", "\n".join(rows) + "\n")


def local_digests() -> str:
    return "".join(f"{digest(p.read_bytes())}  {p.relative_to(ROOT)}\n"
                   for p in sorted(FORMAL.rglob("*.lean")))


def replay(modules: dict[str, Path]) -> None:
    if local_digests() != (EVIDENCE / "added.sha256").read_text():
        raise RuntimeError("Rebuild the changed local modules")
    targets = [*PAPERS.keys(), READERS, CURRENT]
    t1 = run(["leanchecker", "-v", *targets], ROOT, EVIDENCE / "replay.log")
    played = (EVIDENCE / "replay.log").read_text().splitlines()
    if sorted(played) != sorted(f"replaying {m}" for m in modules):
        raise RuntimeError("Replay did not cover precisely the requested modules")
    print(f"Ordinary replay {len(played)} modules {t1:.2f}s", flush=True)
    t2 = run(["leanchecker", "-v", "--fresh", CURRENT], ROOT, EVIDENCE / "fresh.log")
    if (EVIDENCE / "fresh.log").read_text().splitlines() != [f"replaying {CURRENT} with --fresh"]:
        raise RuntimeError("Fresh replay did not confirm the requested root")
    if local_digests() != (EVIDENCE / "added.sha256").read_text():
        raise RuntimeError("Local source changed during replay")
    save("replay-status.txt", f"PASS {len(played)} modules {t1:.2f}s\n"
         f"PASS fresh {CURRENT} {t2:.2f}s\n"
         f"Snapshot {REV}\n"
         f"SHA256 of added.sha256 {digest((EVIDENCE / 'added.sha256').read_bytes())}\n")
    print(f"Fresh kernel replay {t2:.2f}s", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("repo", type=Path)
    ap.add_argument("--phase", choices=["base", "added", "replay", "all"], default="all")
    args = ap.parse_args()
    start = time.monotonic()
    for path in (EVIDENCE, SRC, LIB, WORK / "tmp", WORK / "logs"):
        path.mkdir(exist_ok=True, parents=True)
    environment(args.repo.resolve())
    initial = args.phase in ("base", "all")
    modules, tests = sources(args.repo, initial)
    save("replay-status.txt", f"Pending checks after starting phase {args.phase}\n")
    if initial:
        build(modules, SRC, "fixed", tests)
    if args.phase in ("added", "all"):
        fixed = local_digests()
        build(additions(), FORMAL, "added", [
            Path("Statement.lean"), Path("Dependencies.lean"), Path("Audit.lean")])
        for name, marker in [("Dependencies", "DEPENDENCY_CHECK_PASS"),
                             ("Audit", "AUDIT_PASS 57 modules")]:
            if marker not in (EVIDENCE / f"{name}.log").read_text():
                raise RuntimeError(f"Missing verification marker for {name}")
        if fixed != local_digests():
            raise RuntimeError("Local source changed during build")
        save("added.sha256", fixed)
    if args.phase in ("replay", "all"):
        replay({**modules, **additions()})
    sources(args.repo, False)
    print(f"OK {args.phase} {time.monotonic()-start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
