"""Compare the complete declared theorem list with the Lean axiom report."""

from pathlib import Path
import re
import sys


def declarations(package):
    found = set()
    for source in [Path("formal") / f"{package}.lean", *sorted((Path("formal") / package).glob("*.lean"))]:
        stack = []
        for line in source.read_text().splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                if stack.pop() != line.split()[1]:
                    raise ValueError(f"{source} contains a mismatched namespace")
            elif match := re.match(r"^(?:@\[[^\]]*\]\s+)?(?:theorem|lemma|def|abbrev|structure) (\S+)", line):
                name = ".".join([*stack, match.group(1)])
                if name in found:
                    raise ValueError(f"Repeated declaration {name}")
                found.add(name)
        if stack:
            raise ValueError(f"{source} contains an open namespace")
    return found


def report(names, log):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    checked = set()
    for name, used in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        other = {item.strip() for item in used.split(",")} - allowed
        if other:
            raise SystemExit(f"{name} uses unexpected axioms {other}")
        checked.add(name)
    checked.update(re.findall(r"'([^']+)' does not depend on any axioms", log))
    if names != checked:
        raise SystemExit(f"Declaration list and report differ by {names ^ checked}")
    print(f"Verified {len(checked)} declarations against the standard axiom set.")


def main():
    package = sys.argv[1]
    names = declarations(package)
    if len(sys.argv) == 2:
        print(f"import {package}\n")
        for name in sorted(names):
            print("#print axioms", name)
    else:
        report(names, Path(sys.argv[2]).read_text())


if __name__ == "__main__":
    main()
