"""Reconstruct the Lean slope table using only exact integer arithmetic.

Run without arguments for an independent verification. --check compares
the reconstructed UTF-8 source with Data.lean, --emit writes it to stdout.
Only the 311 cuts are input. No generated files are changed by this script.
"""

from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
from sys import stdout

DEN = 1_610_000
SEAM = 730_000
CUTS = (
    -1610000, -1553006, -1527010, -1516459, -1457665, -1423623, -1400156, -1359114,
    -1350307, -1339978, -1334241, -1327211, -1322643, -1280008, -1252205, -1239715,
    -1237452, -1207193, -1188532, -1187536, -1167695, -1163270, -1153243, -1143975,
    -1133248, -1117353, -1114044, -1101824, -1096812, -1092385, -1091829, -1089791,
    -1087972, -1067072, -1047861, -1029373, -1016849, -1010114, -1009485, -1004801,
    -1003672, -997117, -950395, -930040, -920996, -909051, -898204, -896770,
    -894173, -890974, -876071, -860062, -840960, -838005, -832791, -829633,
    -822758, -811589, -804609, -799995, -792059, -789061, -786002, -781333,
    -772722, -755801, -748811, -735179, -730566, -719624, -703725, -680225,
    -679259, -664930, -635735, -613981, -610351, -598835, -579305, -564949,
    -559414, -555611, -550942, -547901, -519879, -501546, -491824, -490271,
    -471063, -456365, -455485, -441739, -438618, -434700, -424951, -417312,
    -405936, -390819, -387527, -386050, -384730, -369503, -355364, -341735,
    -330461, -326926, -322577, -317661, -275319, -271914, -264332, -252173,
    -241968, -241967, -238821, -236992, -233380, -224633, -210335, -190302,
    -180159, -177261, -173271, -167634, -163898, -157458, -154729, -152017,
    -137587, -123030, -117852, -110699, -106861, -97727, -84384, -65849,
    -49588, -44438, -35433, -24955, -20943, -6363, 1313, 18938,
    22540, 25438, 28980, 33810, 35926, 40733, 45451, 51037,
    55531, 68743, 71881, 93026, 101936, 103362, 104811, 106389,
    134742, 135562, 149242, 151347, 154864, 155526, 182252, 195227,
    201270, 202538, 213647, 217220, 230937, 244239, 255303, 258783,
    263071, 267928, 310603, 313635, 321298, 333043, 342258, 344057,
    347277, 352366, 366109, 366436, 376631, 383347, 395381, 408122,
    413207, 415388, 421337, 435019, 453315, 459655, 468963, 477047,
    482302, 486466, 493440, 511014, 528481, 548869, 555268, 556094,
    564772, 574052, 577522, 580286, 591137, 598666, 606970, 617060,
    627183, 631918, 634798, 641093, 646821, 657905, 685216, 688115,
    690851, 699358, 704881, 715284, 724661, 730000, 743636, 764267,
    765263, 781972, 784553, 788871, 825896, 836073, 846538, 852665,
    863916, 868735, 884098, 901117, 908981, 915446, 919857, 925406,
    931707, 932834, 970409, 987735, 991760, 999967, 1017681, 1018041,
    1029655, 1043744, 1051274, 1062436, 1067299, 1076836, 1085754, 1095283,
    1102689, 1111883, 1120399, 1127502, 1130553, 1137708, 1139804, 1141678,
    1162259, 1165958, 1184176, 1206604, 1218269, 1225877, 1231919, 1233904,
    1240729, 1289172, 1321383, 1332796, 1340486, 1344172, 1362174, 1367462,
    1371680, 1388303, 1398446, 1399895, 1413383, 1444232, 1451662, 1456189,
    1466111, 1475170, 1492777, 1499665, 1499715, 1514527, 1529613, 1541324,
    1550315, 1560469, 1568009, 1583596, 1585689, 1601441, 1610000,
)


@dataclass(frozen=True)
class Interval:
    low: int
    high: int
    colours: tuple[int, ...]
    strength: int
    width: int
    image_left: int
    image_right: int

    @property
    def cap(self):
        return len(self.colours)

    @property
    def word(self):
        return sum(
            colour * 13 ** row
            for colour, mask in enumerate(self.colours)
            for row in range(13) if (mask >> row) & 1
        )

    @property
    def successors(self):
        left = bisect_right(CUTS, self.image_left) - 1
        right = bisect_left(CUTS, self.image_right)
        return range(left, right)


@lru_cache(maxsize=None)
def colouring(differences):
    """Assign each row the first available colour, backtracking as needed."""
    neighbours = [
        sum(1 << j for j in range(13) if differences >> abs(i - j) & 1)
        for i in range(13)
    ]
    order = sorted(range(13), key=lambda i: -neighbours[i].bit_count())
    masks = []

    def search(index, limit):
        if index == 13:
            return tuple(masks)
        row = order[index]
        for colour, mask in enumerate(masks):
            if mask & neighbours[row]:
                continue
            masks[colour] |= 1 << row
            result = search(index + 1, limit)
            if result:
                return result
            masks[colour] = mask
        if len(masks) < limit:
            masks.append(1 << row)
            result = search(index + 1, limit)
            if result:
                return result
            masks.pop()
        return None

    for count in range(1, 14):
        result = search(0, count)
        if result:
            return result
    raise ArithmeticError("colouring failed")


def image(t, side):
    if side:
        return DEN * (44 * t - 117 * DEN), 44 * DEN + 117 * t
    return DEN * (44 * DEN + 117 * t), 117 * DEN - 44 * t


def interval(low, high):
    strength = isqrt(289 * (DEN**2 + max(low * low, high * high)) // 15376) + 1
    linear = max(161 * DEN + 73 * high, 73 * DEN - 161 * low)
    width = (12 * linear + 125 * strength + 15624) // 15625
    differences = sum(
        1 << k for k in range(1, 13)
        if ((low * k - width - 1) // DEN + 1) * DEN <= high * k + width
    )
    side = SEAM <= low
    p, q = image(low, side)
    s, t = image(high, side)
    assert q > 0 and t > 0
    return Interval(low, high, colouring(differences), strength, width,
                    p // q, (s + t - 1) // t)


def potentials(bands):
    values = [750] * len(bands)
    while True:
        changed = False
        for i, band in enumerate(bands):
            threshold = (4 * band.cap * values[i] + 14) // 15
            if threshold > 7500:
                raise ArithmeticError("potential outside certified bounds")
            for j in band.successors:
                if values[j] < threshold:
                    values[j] = threshold
                    changed = True
        if not changed:
            return values


def perturb(value):
    factor = 1
    rank = 0
    while value % (4 * factor) == 0:
        factor *= 4
        rank += 1
    return value * (900000 + rank)


def verify(bands, weights):
    """Verify the packed colours and both integer transitions independently."""
    assert DEN * 73 == SEAM * 161
    assert len(bands) == 310 and SEAM in CUTS
    assert tuple(sorted(set(CUTS))) == CUTS
    assert CUTS[0] == -DEN and CUTS[-1] == DEN
    assert min(weights) >= 750 and max(weights) <= 7500
    equal = edges = 0
    for i, band in enumerate(bands):
        for t in (band.low, band.high):
            assert 289 * (DEN**2 + t*t) <= 15376 * band.strength**2
            total = abs(117 * DEN - 44 * t) + abs(44 * DEN + 117 * t)
            assert 12 * total + 125 * band.strength <= 15625 * band.width
            p, q = image(t, band.low >= SEAM)
            assert q * band.image_left <= p <= q * band.image_right
        row = [band.word // 13**j % 13 for j in range(13)]
        assert max(row) < band.cap
        for j in range(13):
            for k in range(1, j + 1):
                if row[j] != row[j - k]:
                    continue
                first = (band.low * k - band.width - 1) // DEN + 1
                assert (first - 1) * DEN + band.width < band.low * k
                assert band.high * k + band.width < first * DEN
        assert -DEN <= band.image_left < band.image_right <= DEN
        indices = band.successors
        assert indices and CUTS[indices.start] <= band.image_left
        assert CUTS[indices.stop] >= band.image_right
        for j in indices:
            edges += 1
            a, b = weights[i], weights[j]
            assert 4 * band.cap * a <= 15 * b
            equal += int(4 * band.cap * a == 15 * b)
            assert 4_000_000 * band.cap * perturb(a) <= 14_999_985 * perturb(b)
    return edges, equal


def argument(n):
    return f"({n})" if n < 0 else str(n)


def expression(entries, indent=2):
    if len(entries) == 1:
        return entries[0][1]
    middle = len(entries) // 2
    cut = argument(entries[middle][0])
    sep = "\n" + " " * (indent + 2)
    below = expression(entries[:middle], indent + 2)
    above = expression(entries[middle:], indent + 2)
    return f".fork {cut}{sep}({below}){sep}({above})"


def render(bands, weights):
    leaves = []
    for band, weight in zip(bands, weights):
        entry = (band.cap, weight, band.word, band.strength, band.width,
                 band.image_left, band.image_right)
        leaves.append((band.low, ".leaf ⟨" + ", ".join(map(str, entry)) + "⟩"))
    blocks = []
    src = "import SliceOscillations.Certified.Tree\n\n"
    src += "/-! Integer certificate for the signed slope chart. -/\n\n"
    src += "noncomputable section\nnamespace SliceOscillations.Certified.Data\n\nopen Tree\n"
    for i in range(0, len(leaves), 10):
        name = f"block{i // 10:02d}"
        src += f"\ndef {name} : Table :=\n  {expression(leaves[i:i+10])}\n"
        blocks.append((leaves[i][0], name))
    src += f"\ndef chart : Table :=\n  {expression(blocks)}\n\n"
    src += "end SliceOscillations.Certified.Data\n"
    return src.encode("utf-8")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path, metavar="DATA_LEAN")
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with Python assertions enabled")
    bands = [interval(low, high) for low, high in zip(CUTS, CUTS[1:])]
    weights = potentials(bands)
    edges, equal = verify(bands, weights)
    data = render(bands, weights)
    if args.check and data != args.check.read_bytes().replace(b"\r\n", b"\n"):
        parser.error("Data.lean differs from the reconstruction")
    if args.emit:
        stdout.buffer.write(data)
        return
    print("closed intervals", len(bands))
    print("potential range", min(weights), max(weights), "distinct", len(set(weights)))
    print("capacities", sorted(Counter(b.cap for b in bands).items()))
    print("successors checked", edges, "equality cases", equal)
    print("Data.lean SHA256", sha256(data).hexdigest())


if __name__ == "__main__":
    main()
