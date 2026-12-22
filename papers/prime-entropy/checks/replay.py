"""Rebuild and check the two endpoint pairs and all seven middle bounds.

Run python3 replay.py in this directory or from its parent. The partition
is generated afresh. OMP_NUM_THREADS sets the number of concurrent slices.
"""

import hashlib
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
CASES = [(0, 0), (0, 7), (0, 11), (1, 5), (1, 7), (1, 11), (1, 0)]


def replay():
    os.environ.setdefault("OMP_NUM_THREADS", "4")
    sources = sorted(HERE.glob("*.hpp")) + [HERE / "verify.cpp", HERE / "endpoints.py"]
    for file in sources:
        print(hashlib.sha256(file.read_bytes()).hexdigest(), file.name, flush=True)

    subprocess.run([sys.executable, "endpoints.py"], cwd=HERE, check=True)
    compiler = os.environ.get("CXX", "g++")
    subprocess.run([compiler, "--version"], check=True)
    with TemporaryDirectory() as work:
        binary = Path(work) / "verify"
        for five, period in CASES:
            flags = [
                "-std=c++20", "-Wall", "-Wextra", "-Wshadow", "-O3", "-fopenmp",
                "-fsanitize=undefined", "-fno-sanitize-recover=all",
                f"-DFIVE={five}", f"-DPERIOD={period}",
            ]
            subprocess.run(
                [compiler, *flags, "verify.cpp", "-o", binary], cwd=HERE, check=True
            )
            subprocess.run([binary], cwd=HERE, check=True)
    print("PASS for both endpoint pairs and all seven middle bounds")


if __name__ == "__main__":
    replay()
