"""Build rightphase and verify its strictphase input.
Arguments: a Lake project containing the pinned dependencies,
the strictphase project directory and optionally one or more old object roots.
The default without object roots recompiles and replays the whole dependency closure.
"""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
PINS = {
    "mathlib": "8a178386ffc0f5fef0b77738bb5449d50efeea95",
    "plausible": "83e90935a17ca19ebe4b7893c7f7066e266f50d3",
    "LeanSearchClient": "c5d5b8fe6e5158def25cd28eb94e4141ad97c843",
    "importGraph": "48d5698bc464786347c1b0d859b18f938420f060",
    "proofwidgets": "3c52dee17f0cd89c1ec14de78920d1bdaa3d26b3",
    "aesop": "7152850e7b216a0d409701617721b6e469d34bf6",
    "Qq": "707efb56d0696634e9e965523a1bbe9ac6ce141d",
    "batteries": "756e3321fd3b02a85ffda19fef789916223e578c",
    "Cli": "7802da01beb530bf051ab657443f9cd9bc3e1a29",
}


def digest(data):
    return sha256(data).hexdigest()


def git(repo, *args):
    return sp.check_output(["git", "-C", repo, *args])


def packages(repo):
    deps = []
    for name, rev in PINS.items():
        folder = repo / ".lake/packages" / name
        assert git(folder, "rev-parse", "HEAD").decode().strip() == rev, folder
        assert not git(folder, "status", "--porcelain", "--untracked-files=no"), folder
        obj = folder / ".lake/build/lib/lean"
        if obj.is_dir():
            deps.append(obj.resolve(strict=True))
        print("DEPENDENCY", name, rev, obj.is_dir())
    return deps


def local_sources():
    data = {".".join(f.relative_to(HERE).with_suffix("").parts): f.read_bytes()
            for f in HERE.rglob("*.lean")}
    return data


def imports(data):
    return re.findall(r"^import ([\w.]+)", data.decode(), re.M)


def relative(mod, ext):
    return Path(mod.replace(".", "/") + ext)


def inputs(data, prior):
    receipt = (prior / "audit/verify-1.log").read_bytes()
    assert digest(receipt) == "6b8bf73af133beef74a0589b917482458a59a1f3e82e79c03dba4616312139bb"
    previous = {n: (s, o) for n, s, o in re.findall(
        r"^PAIR ([\w.]+) ([0-9a-f]{64}) ([0-9a-f]{64})$",
        receipt.decode(), re.M)}
    assert len(previous) == 143
    print("PIN strictphase verify-1.log", digest(receipt))
    for mod, (expected, _) in previous.items():
        src = (prior / "formal" / relative(mod, ".lean")).read_bytes()
        assert digest(src) == expected, mod
        assert mod not in data, mod
        data[mod] = src
    modules = [n for n in imports(data["Routes"]) if not n.startswith("Lean.")]
    assert len(modules) == len(set(modules)) == 154
    assert set(data) == set(modules) | {"Routes"}
    new = [n for n in modules if n not in previous]
    assert len(new) == 11 and all(n.startswith("RP") for n in new)
    needed = {"RPMatrix", "RPPacking"}
    for mod in reversed(new):
        assert mod in needed, mod
        needed.update(n for n in imports(data[mod]) if n.startswith("RP"))
    assert set(new) == needed
    source = {}
    for mod in [*modules, "Routes"]:
        src = data[mod]
        for dep in imports(src):
            assert dep.startswith(("Mathlib.", "Lean.")) or dep in source, (mod, dep)
        plain = re.sub(r'"[^"]*"|--[^\n]*|/-.*?-/', '', src.decode(), flags=re.S)
        assert not re.search(r"\b(?:axiom|unsafe|admit|sorry|native_decide)\b", plain), mod
        print("SOURCE", mod, digest(src))
        source[mod] = src
    return modules, source, previous


def build(root, deps, modules, source, previous, old_roots):
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [root, *deps]))
    env["LEAN_NUM_THREADS"] = "2"
    env["TMPDIR"] = str(root)
    bindir = Path(sp.check_output(["lean", "--print-prefix"], cwd=root, env=env,
                                   text=True).strip()) / "bin"
    lean = bindir / "lean"
    version = sp.check_output([lean, "--version"], cwd=root, env=env, text=True).strip()
    assert "version 4.29.0," in version
    print(version, flush=True)

    def run(*args):
        sp.run(args, cwd=root, env=env, check=True)

    for mod, src in source.items():
        f = root / relative(mod, ".lean")
        f.parent.mkdir(exist_ok=True, parents=True)
        f.write_bytes(src)
        assert all(not (dep / relative(mod, ".olean")).exists() for dep in deps), mod
    flags = ["-j2", "-t0", "-DwarningAsError=true"]
    objects = {}
    pending = []
    for name in modules:
        out = relative(name, ".olean")
        if name in previous and old_roots:
            candidates = [p / out for p in old_roots if (p / out).is_file()]
            assert candidates, name
            artifact = candidates[0].read_bytes()
            assert digest(artifact) == previous[name][1], name
            assert all(p.read_bytes() == artifact for p in candidates[1:])
            (root / out).write_bytes(artifact)
            print("REUSE", name)
        else:
            run(lean, *flags, "-o", out, relative(name, ".lean"))
            pending.append(name)
        objects[name] = digest((root / out).read_bytes())
        print("PAIR", name, digest(source[name]), objects[name], flush=True)
    run(lean, *flags, "Routes.lean")
    print("REPLAY", len(pending), flush=True)
    run(bindir / "leanchecker", "-v", *pending)
    for mod in modules:
        assert objects[mod] == digest((root / relative(mod, ".olean")).read_bytes())
    for mod, src in source.items():
        assert src == (root / relative(mod, ".lean")).read_bytes()


def main():
    if not __debug__:
        raise RuntimeError("Python assertions are required")
    os.environ["GIT_OPTIONAL_LOCKS"] = "0"
    repo = Path(sys.argv[1]).resolve(strict=True)
    deps = packages(repo)
    prior = Path(sys.argv[2]).resolve(strict=True)
    old_roots = [Path(p).resolve(strict=True) for p in sys.argv[3:]]
    data = local_sources()
    modules, source, previous = inputs(data.copy(), prior)
    with TemporaryDirectory(prefix="rightphase-") as tmp:
        build(Path(tmp), deps, modules, source, previous, old_roots)
    assert data == local_sources()
    assert all((prior / "formal" / relative(n, ".lean")).read_bytes() == source[n]
               for n in previous)
    print("PASS isolated build, source and object checks, declarations and kernel replay")


if __name__ == "__main__":
    main()
