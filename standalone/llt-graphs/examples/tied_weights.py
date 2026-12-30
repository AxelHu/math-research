"""Tests on actual marked covariants. Standard-library rational elimination."""
from itertools import product
from cut_walls import costs, minimum_caps, numerator, ranks, weyl
from springer_cuts import quotient


def main():
    count = total = endomorphism = 0
    for p in range(2, 8):
        for cuts in product((1, 2), repeat=p-1):
            options = [range(u, max(u, d)+1) for u, d in zip(minimum_caps(cuts), cuts)]
            for gaps in product(*options):
                for r in range(1, p+1):
                    # Keep every strict entry of the mark, even those giving zero.
                    dim = ranks(cuts, gaps, r, 1)[0] if r < p else +numerator(cuts, gaps)
                    target = weyl(cuts, gaps, r)
                    assert sum(dim.values()) == target, (cuts, gaps, r, dim, target)
                    if p <= 5 and r < p:
                        assert quotient(cuts, gaps, r) == dim
                        endomorphism += 1
                    count += 1
                    total += target
                costs.cache_clear()
                ranks.cache_clear()
            numerator.cache_clear()
            quotient.cache_clear()
        print("through", p, "comparisons", count, "dimension", total,
              "full mark", endomorphism)


if __name__ == "__main__":
    main()
