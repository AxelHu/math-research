"""Exact linear check for the independent localization lemma."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
import sys

here = Path(__file__).resolve().parent
path = Path(sys.argv[1]) if len(sys.argv)>1 else here / 'check_eight_linear.py'
proof = run_path(str(path))
matrix = proof['MAT']
weight = proof['WEIGHT']
unit = proof['unit']
dot = proof['dot']
vertices = proof['vertices']
solve = proof['linear_vertex']


def feasible(bound):
    constraints = [(unit(6, i, -1), 0) for i in range(3, 6)]
    constraints.append(((*weight, 1, 1, 1), Q('1.849')))
    for i, row in enumerate(matrix):
        constraints.append(((*row, *unit(3, i, Q(-2, 3))), bound))
    return vertices(constraints)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required for the certificate')
    # Verify boundedness of the two rational six-dimensional polytopes.
    multipliers = solve([(r, -w) for r, w in zip(zip(*matrix), weight)])
    assert all(0 < x < 1 for x in multipliers)
    normalized = feasible(1)
    coordinate_bounds = tuple(max(abs(x[i]) for x in normalized) for i in range(3))
    assert all(a < 3 for a in coordinate_bounds)

    bounds = [(min(x[i] for x in normalized), max(x[i] for x in normalized)) for i in range(3)]
    signed = [(1000*lo//1, -((-1000*hi)//1)) for lo, hi in bounds]
    assert signed == [(-1332, 1367), (-1027, 2865), (-2245, 1844)]
    print('signed bounds x1000', signed)
    print('coordinate maxima after normalization', tuple(map(str, coordinate_bounds)))
    print('outward rounded x1000', tuple(-((-1000*a)//1) for a in coordinate_bounds))
    R = 9*(1+Q(1, 100000))/(1-Q(9, 10000000))
    err = Q(1, 100000) + R/10000000
    assert R < 10 and err < Q(1, 10000)
    print('self-consistent radius and error', R, err)
    localized = feasible(Q('1.0001'))
    lower_cost = min(dot((*weight, 1, 1, 1), x) for x in localized)
    max_penalty = max(sum(x[3:]) for x in localized)
    print('cost lower bound', lower_cost, 'total penalty upper bound', max_penalty)
    print('outward scaled x10000', 10000*lower_cost//1, -((-10000*max_penalty)//1))
    assert lower_cost >= Q('-1.1492') and max_penalty <= Q('4.5115')
    print('DIRECT_LOCALIZATION_PASS')
