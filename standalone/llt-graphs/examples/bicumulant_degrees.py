"""Check the non-anchored weight example on the cumulant of four single rows.

Unnormalized hook and two-row Schur coefficients are computed independently
from the row lengths in each term. Pack nonnegative integer coefficients in
base 2**80 up to the final signed summation. A block product enumerates at
most 2**74 subsets or binary words, so there is no carry.
"""
from itertools import combinations
from math import comb, factorial
from cumulant_checks import blocks


sizes = (10, 13, 15, 36)
weights = (4, 6, 9)
size = sum(sizes)
width = 10
bits = width*8
assert size < bits


def coefficients(number):
    assert number >= 0
    data = number.to_bytes((number.bit_length()+bits-1)//bits * width, "little")
    return [int.from_bytes(data[i:i+width], "little") for i in range(0, len(data), width)]


def hooks(lengths):
    # Exterior powers on the union of the rows, omitting one constant vector.
    values = [1]
    for b, k in enumerate(lengths):
        for j in range(int(b == 0), k):
            values.append(0)
            for i in range(len(values)-1, 0, -1):
                values[i] += values[i-1] << (bits*j)
    return values


def binary(lengths):
    # An added smaller letter contributes one inversion per preceding larger
    # letter in the current row. Only the total number survives a row cut.
    values = [1]
    for k in lengths:
        following = [0]*(len(values)+k)
        for offset, base in enumerate(values):
            a = [base]
            for j in range(k):
                a.append(0)
                for i in range(j+1, 0, -1):
                    a[i] = (a[i] << (bits*i)) + a[i-1]
            for i, v in enumerate(a):
                following[offset+i] += v
        values = following
    return values[:size//2+1]


def divide(seq):
    # Exact divisions by q**d - 1, with a remainder check at each step.
    out = seq.copy()
    for d in weights:
        next_seq = [0]*max(0, len(out)-d)
        for i in range(len(out)-1, d-1, -1):
            next_seq[i-d] = out[i]
            out[i-d] += out[i]
        assert not any(out[:d])
        out = next_seq
    return out


def check_ratio():
    for parts in combinations(sizes, 3):
        a = [1]
        for d in parts:
            a = [x-y for x, y in zip([0]*d+a, a+[0]*d, strict=True)]
        if parts == (10, 15, 36):
            assert divide(a)[19] == -1
        else:
            assert any(sum(x % e == 0 for x in parts) < sum(x % e == 0 for x in weights)
                       for e in (2, 3, 4))
    print("Every anchored ratio excluded, integral ratio coefficient at 19 is -1.")


def check(expand):
    polys = None
    for p in blocks(len(sizes)):
        lengths = sorted((sum(a for a, v in zip(sizes, p, strict=True) if i == v)
                          for i in set(p)), reverse=True)
        mu = (-1)**max(p) * factorial(max(p))
        term = expand(lengths)
        if polys is None:
            polys = [[0]*(comb(size, 2)+1) for _ in term]
        for i, packed in enumerate(term):
            a = coefficients(packed)
            assert sum(a) == comb(size-int(expand == hooks), i)
            for e, c in enumerate(a):
                polys[i][e] += mu*c
                if expand == binary and i+1 < len(polys):
                    polys[i+1][e] -= mu*c
    positive = []
    for i, poly in enumerate(polys):
        out = divide(poly)
        assert min(out) >= 0 and bool(sum(out)) == (i > 0)
        if i:
            positive.append(sum(x != 0 for x in out))
    print(expand.__name__, "shapes", len(polys), "positive", len(positive),
          "nonzero coefficients", sum(positive), flush=True)
    return divide(polys[1])


if __name__ == "__main__":
    check_ratio()
    assert check(hooks) == check(binary)
