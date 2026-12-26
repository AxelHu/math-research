"""Independently check short ternary words, their displacements and entropies.

Usage: python3 tools/check_ternary_projections.py [--tables path]
Only the Python 3.10+ standard library is required. Entropy inequalities
are tested by integer powers. All signs and both coordinate axes occur.
"""
import argparse
from collections import Counter
from itertools import product
from math import gcd, log2, prod
from pathlib import Path


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def order(n):
    exponent = 0
    while n % 3 == 0:
        n //= 3
        exponent += 1
    return exponent, n


def entropy_product(histogram):
    return prod(k**(k*count) for k,count in Counter(histogram.values()).items())


def orbit_test():
    # Use signed, deliberately asymmetric lists. Test every stride, not just units.
    trials = 0
    for size in range(1,32,2):
        values = [(i*i - 7*i + 11) % 23 - 11 for i in range(size)]
        for r in range(size):
            sums = values[:]
            for k in range(1,7):
                half = 2**(k-1)
                sums = [v+sums[(x-half*r)%size] for x,v in enumerate(sums)]
                for x,v in enumerate(sums):
                    check(v-sums[(x-r)%size] == values[x]-values[(x-2*half*r)%size],
                          (size,r,k,x,'endpoints'))
                    trials += 1
    return trials


def cost(letters, n, p, q, previous):
    total = 4**n
    histogram = Counter(p*x + q*y for x,y in product(letters, repeat=2))
    check(sum(histogram.values()) == total, (n, p, q, 'total mass'))
    check((len(histogram) < total) == (2*max(abs(p),abs(q)) < 3**n),
          (n, p, q, 'first hit'))
    # If M is the product below, H = 2n - log2(M) / total.
    mass = entropy_product(histogram)
    residue = Counter()
    for value,count in histogram.items():
        residue[value % 3**n] += count
    lower = entropy_product(residue)
    width = abs(p)+abs(q)
    check(mass <= lower <= mass*(2*width+1)**total, (n,p,q,'carry loss'))
    for j in range(1,n//2+1):
        bound = previous[j][1]**(4**(n-j)) * previous[n-j][1]**(4**j)
        check(lower <= bound, (n,p,q,j,'superadditivity'))
    # Full entropy increments fall and residue increments rise.
    old,old_mod,already = previous[n-1]
    check(lower*old**4 >= mass*old_mod**4, (n,p,q,'nested bounds'))
    if n > 1:
        before,before_mod,_ = previous[n-2]
        check(mass*before**16 >= old**8, (n,p,q,'full concavity'))
        check(lower*before_mod**16 <= old_mod**8, (n,p,q,'residue convexity'))
    left = 1 << (2*n*total)
    right = 3**(n*total)*mass
    check(left != right and (not already or left < right), (n,p,q,'strict switch'))
    previous[n] = mass,lower,left < right
    tests = 0
    for m in range(1,n+1):
        size = 3**m
        if 2*2**m*width+1 >= size:
            continue
        # The last m digits, with the true carry from the preceding n-m.
        chunk = Counter()
        for value,count in histogram.items():
            chunk[(value // 3**(n-m)) % size] += count
        deviation = max(abs(size*chunk[x] - total) for x in range(size))
        check(deviation*(1+2*size*2**m)**2 >= total, (n,p,q,m,'power loss'))
        tests += 1
    if p*q == 0:
        check(mass == 2**(n*total), (n, p, q, 'axis'))
        label = 'axis'
    else:
        a,u = order(p)
        b,v = order(q)
        if abs(u) == abs(v):
            check(mass**2 == 2**((n-min(n,abs(a-b)))*total), (n, p, q, 'aligned'))
            label = 'aligned'
        else:
            if (u-v) % 3:
                v = -v
            delay,_ = order(u-v)
            check(delay > 0, (n, p, q, 'missed digit'))
            active = max(0, n-max(a,b)-delay)
            # 8*H >= active*(17 - 3*log2(3)).
            check((3**(3*active*total) << (16*n*total)) >=
                  (mass**8 << (17*active*total)),
                  (n, p, q, 'off-axis lower bound'))
            label = 'separated'
    return label, len(histogram), len(residue), 2*n-log2(mass)/total, 2*n-log2(lower)/total, tests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tables', type=Path)
    args = parser.parse_args()
    lines = ['n\tp\tq\tclass\tlabels\tresidues\tfull_bits_display_only\tresidue_bits_display_only\twinner']
    counts = Counter()
    words = 0
    normals = [(p,q) for p,q in product(range(-12,13),repeat=2) if gcd(p,q) == 1]
    previous = {pair:{0:(1,1,False)} for pair in normals}
    superadditive = 0
    chunks = 0
    for n in range(1,8):
        letters = [sum(x * 3**i for i,x in enumerate(bits))
                   for bits in product((0,1),repeat=n)]
        radius = (3**n-1)//2
        check({x-y for x,y in product(letters, repeat=2)} ==
              set(range(-radius,radius+1)), (n, 'displacements'))
        for p,q in normals:
            label,size,residues,entropy,low,tests = cost(letters,n,p,q,previous[p,q])
            chunks += tests
            superadditive += n//2
            winner = 'line' if previous[p,q][n][2] else 'plane'
            lines.append(f'{n}\t{p}\t{q}\t{label}\t{size}\t{residues}\t{entropy:.9f}\t{low:.9f}\t{winner}')
            counts[label] += 1
            words += 4**n
    print('PASS',len(normals),'primitive signed normals, lengths 1 through 7,')
    print(sum(counts.values()),'histograms and',words,'word/normal combinations.')
    print('Exact integer checks:',dict(counts))
    print('PASS',superadditive,'residue superadditivity tests,',chunks,'chunk tests,')
    print('and',orbit_test(),'binary shift endpoint identities.')
    if args.tables:
        args.tables.mkdir(exist_ok=False,parents=True)
        (args.tables/'entropy.tsv').write_text('\n'.join(lines)+'\n',encoding='utf-8')


if __name__ == '__main__':
    main()
