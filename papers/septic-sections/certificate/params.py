"""Reuse the sextic coordinates, jets and symmetries from the preceding certificate."""

from collections import Counter
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions required")
base = Path(__file__).resolve().parent
sys.path.insert(0, str(base.parents[1] / "sextic-trees/certificate"))
from geometry import basis, cut, exps, image, lines, motions, p


def classes():
    for row in (base / "classes.txt").read_text().splitlines():
        j, d, g, k, *I = map(int, row.split())
        assert d in (12, 13) and 2 <= k <= 8 and len(I) == 6 * k - d
        assert all(0 <= i < 108 for i in I) and max(Counter(I).values(), default=0) <= 4
        yield j, d, g, k, I
