"""Integer checks for The first rate window from finite observations.

Python 3.10+, standard library. The transfer test uses short synthetic delays.
"""
from collections import Counter
from itertools import product


def require(ok, message):
    if not ok:
        raise ValueError(message)


def languages(d, q):
    """Enumerate one-column languages and verify the change of variables."""
    def cap(a):
        return d - a

    alphabet = [(a, c) for a in range(2) for c in range(cap(a)+1)]
    words = []
    for start in range(d+1):
        seen = set()
        rows = set()
        for word in product(alphabet, repeat=q):
            old = start
            tags = []
            for a, c in word:
                tags.append((a, old+c))
                old = c
            seen.add(tuple(tags))

            transformed = []
            last = 0
            for i, (a, label) in enumerate(tags):
                last = label - last
                transformed.append((a, last if i % 2 == 0 else cap(a)-last))
            rows.add(tuple(transformed))

            inverse = []
            last = 0
            for i, (a, entry) in enumerate(transformed):
                u = entry if i % 2 == 0 else cap(a)-entry
                inverse.append((a, last+u))
                last = u
            require(tags == inverse, ("inverse", d, start, word))
        shifted = [(a, c+start) for a, c in alphabet]
        require(rows == set(product(shifted, repeat=q)), "translated alphabet")
        require(len(seen) == len(alphabet)**q, "size at each start")
        words.append(seen)
    return words


def projection_count(states, length, q):
    total = 0
    for mask in range(1 << length):
        count = len({p & mask for p in states})
        total += count * (3**q - 1)**mask.bit_count()
    return total


def families():
    checks = 0
    for length, horizon in ((1, 5), (2, 3), (3, 2)):
        last = {}
        for q in range(horizon+1):
            zero, one = languages(1, q)
            require(zero & one == {((0, 1),)*q}, "common strings")
            # For each output, record the set of possible starts as a bit mask.
            histogram = Counter()
            for output in product(zero | one, repeat=length):
                possible = 0
                for state in range(1 << length):
                    if all(col in (zero, one)[(state >> i) & 1]
                           for i, col in enumerate(output)):
                        possible |= 1 << state
                histogram[possible] += 1
            for mask in range(1, 1 << (1 << length)):
                states = {i for i in range(1 << length) if (mask >> i) & 1}
                total = sum(n for origins, n in histogram.items() if mask & origins)
                expected = projection_count(states, length, q)
                require(total == expected, ("projection", length, q, mask))
                if q >= 2:
                    require(total**(q-1) <= last[mask]**q, "slope")
                last[mask] = total
                checks += 1
    print("direct matrix counts for all listed binary families:", checks)


def transfer():
    """Copy a nontrivial width-4 history through 4- and 16-site offsets."""
    base, width, horizon = 6, 64, 6
    blocks = list(product(range(4), repeat=2))
    shifts = list(product(range(2), repeat=2))
    numerator = sum(base**(22-e-i-j) for e in (0, 2)
                    for i in (0, 4) for j in (0, 16))
    realizations = 0
    for phase in range(horizon):
        ranks = {(i, j): (i+2*j+phase) % horizon for i, j in blocks}
        active = [(i, j) for i, j in blocks
                  if i < 3 and j < 3 and ranks[i, j] <= horizon-4]
        seen = set()
        observed = set()
        for choices in product(range(2), repeat=len(active)):
            first = [[0]*width for _ in range(horizon)]
            second = [[0]*width for _ in range(horizon)]
            for (i, j), bit in zip(active, choices):
                t = ranks[i, j]
                loc = 4*i + 16*j
                second[t][loc] = bit
                if not bit:
                    # This and the bit-one choice have the same old scalar.
                    for a, b in shifts:
                        target = loc + 4*a + 16*b
                        for delta in (0, 2):
                            first[t][target+delta] += 1
                for row in range(t+1, horizon):
                    for x in range(loc, loc+4):
                        second[row][x] = 1 - second[row-1][x]
            values = []
            previous = 0
            for a, c in zip(first, second):
                require(all(x+y <= 1 for x, y in zip(a, c)), "raw alphabet")
                left = right = 0
                for x, y in zip(a, c):
                    left = base*left+x
                    right = base*right+y
                values.append(base**22 * left + numerator * (previous+right))
                previous = right
            observed.add(tuple(values))
            seen.add(tuple(second[-1]))
            realizations += 1
        require(len(observed) == 1, "fixed scalar observations")
        require(len(seen) == 1 << len(active), "transferred states")
    print("histories checked in the mixed-radix transfer:", realizations)


if __name__ == "__main__":
    for d in range(1, 5):
        for q in range(5):
            languages(d, q)
    families()
    transfer()
    print("PASS")
