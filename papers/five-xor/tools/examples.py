"""Small exact checks for the five-player construction. Python 3.10+."""
from itertools import combinations_with_replacement, product


def bit(x, i):
    return x >> i & 1

def pair(x, y):
    return ((x >> 1) & y & 0x555).bit_count() % 2

def form(x, y):
    return pair(x, y)^pair(y, x)

def rank(rows):
    basis = {}
    for v in rows:
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
    return len(basis)


def defect(frame):
    # One equation for every basis pair in R x R^perp.
    pairs = list(product(frame[:6], frame[6:]))
    def flatten(f):
        return sum(f(x, y) << i for i, (x, y) in enumerate(pairs))
    rows = []
    for start in (0, 4, 8):
        for i, j in combinations_with_replacement(range(start, start+4), 2):
            rows.append(flatten(lambda x, y: (bit(x, i) & bit(y, j)) ^
                            (i != j and bit(x, j) & bit(y, i))))
    constant = flatten(pair)
    assert rank(rows) == 28 and rank(rows + [constant]) == 29
    witness = sum(r << (6*i) for i, r in enumerate((25, 54, 54, 15, 46, 0)))
    assert (witness & constant).bit_count() % 2 == 1
    assert all((witness & row).bit_count() % 2 == 0 for row in rows)
    cross = constant
    for index, row in enumerate(rows):
        if bit(544441611, index):
            cross ^= row
    u, v = 13, 36
    assert cross == sum((bit(u, i) & bit(v, j)) << (6*i+j)
                         for i, j in product(range(6), repeat=2))
    return u, v



def coordinates(frame, x):
    # Each adjacent pair of a symplectic basis has pairing one.
    return sum(form(x, frame[i^1]) << i for i in range(12))


def check_game():
    frame = [2895, 3110, 1460, 764, 2241, 3812, 631, 1697, 2143, 659, 2015, 3290]
    standard = [1<<i for i in range(12)]
    assert all(form(x, y) == (j == (i^1)) for i, x in enumerate(frame)
               for j, y in enumerate(frame))
    for part in [frame[:6], frame[6:]]:
        for start in (0, 4, 8):
            assert rank(part + standard[start:start+4]) == 10
    u, v = defect(frame)
    print("Rank of the system and augmentation: 28 and 29.")
    print("Minimum cross rank 1. Rank-one factors:", u, v)
    project = [coordinates(frame, x) for x in range(4096)]
    def B(x, y):
        return pair(x, y) ^ pair(project[x], project[y])
    def phase(x):
        linear = sum(B(i, i) for i in standard if x & i)
        mixed = sum(B(i, j) for i in standard for j in standard
                    if i < j and x & i and x & j)
        return (linear + 2*mixed) % 4
    phases = [phase(x) for x in range(4096)]
    def weight(x):
        return ((x >> 1) & x & 0x555).bit_count()
    minus = 0
    for x in range(4096):
        for y in standard:
            assert (phases[x]+phases[y]-phases[x^y]) % 4 == 2*B(x, y)
        sign = (phases[x]+weight(x)+weight(project[x])) % 4
        assert sign in (0, 2)
        minus += sign == 2
    print("All 4096 signs and 49152 generator equations checked.")
    print("Negative signs:", minus)



def check_forms():
    # Matrices of size 4 are encoded row by row in a 16-bit integer.
    def transpose(x):
        return sum(bit(x, 4*j+i) << (4*i+j) for i, j in product(range(4), repeat=2))
    def mul(x, y):
        return sum((sum(bit(x, 4*i+k)*bit(y, 4*k+j) for k in range(4)) & 1)
                   << (4*i+j) for i, j in product(range(4), repeat=2))
    units = [1<<i for i in range(16)]
    J = sum(1<<(4*i+(i^1)) for i in range(4))
    tally = {}
    for A in range(1<<16):
        At = transpose(A)
        if mul(At, J)^mul(J, A) != J:
            continue
        d = 16-rank(mul(A, x)^mul(x, A) for x in units)
        eq = [mul(At, x)^mul(x, A)^x for x in units]
        sym = [a | ((x^transpose(x))<<16) for a, x in zip(eq, units)]
        alt = [a | ((x & 0x8421)<<32) for a, x in zip(sym, units)]
        assert 16-rank(eq) == d <= 8
        assert 2*(16-rank(alt)) == 2*(16-rank(sym)) == d
        tally[d] = tally.get(d, 0)+1
    assert sum(tally.values()) == 1024
    print("Adjoint equation in dimension four, counts by centralizer dimension:", tally)

if __name__ == "__main__":
    check_game()
    check_forms()
