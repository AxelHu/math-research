"""An independent parity check of the four-letter coefficient identity."""
from itertools import combinations, permutations, product


def interleave(left, right):
    """Keep multiplicities, including the possible equal-letter merger."""
    if not left or not right:
        yield left + right
        return
    for rest in interleave(left[1:], right):
        yield left[0] + rest
    for rest in interleave(left, right[1:]):
        yield right[0] + rest
    if left[0] == right[0]:
        for rest in interleave(left[1:], right[1:]):
            yield left[0] + rest


def products(u, v):
    # E_i is digit i and O_j is letter ABCD[j].
    yield u + u, v + v
    for a, b in [(u, v), (v, u)]:
        for i, j in combinations("123", 2):
            yield i + a, j + b
            yield i, j + a + b
        yield b, a + "32"
        yield a, "2" + a + b
        yield "2", a + a + b
        yield "2", a + b
        yield b, "3" + a + a
        yield a, a + b + b


def expanded_probes():
    for a, b, c in permutations("BCD"):
        rows = [
            (a + "A" + b + c, ["1223", "1332", "322", "3322"]),
            (a + b + "A" + c, ["2131", "2331"]),
            (a + b + c + "A", ["3121", "3221"]),
        ]
        for assignment, probes in rows:
            for probe in probes:
                for letters in product(*[(i, assignment[int(i)]) for i in probe]):
                    yield "".join(letters)


def parity(words):
    result = set()
    for word in words:
        result.symmetric_difference_update([word])
    return result


if __name__ == "__main__":
    lhs = parity(expanded_probes())
    rhs = parity(word for u, v in combinations("BCD", 2)
                 for left, right in products(u, v)
                 for word in interleave(left, right))
    if lhs != rhs or not lhs:
        raise ValueError("Coefficient identity failed")
    print("Both expansions have the same", len(lhs), "odd coefficients.")
