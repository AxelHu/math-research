<!-- 156 additive -->
# Quadric sections and two gaps on the Fermat septic

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Finite check](certificate) · [Lean library](../../formal/SepticQuadrics.lean)

On `x⁷+y⁷+z⁷+w⁷=0`, the only geometrically integral curves defined over
the rationals of geometric genus zero through degree **17** are the three
pairing lines. This does not assume a rational point on the normalization.
There are no such integral curves of **any** genus in degrees 15 or 17.
In degree 16 a curve would map nontrivially onto a genus-one curve.
For every prime p ≥ 7 we also classify the degree 2p curves on the
corresponding Fermat surface as quadric sections or binomial residuals.

This extends [the degree-13 result](../septic-sections).
A calculation at 11 treats all quadrics. In the doubled-star case the
local equation of a quadric excludes the two potentially wild orders
in [the angular differential argument](../sextic-trees).

The geometric results are unconditional. **Assuming non-density** on
the septic, primitive nontrivial equal sums of two seventh powers with
positive roots ≤ B number O(B^(1/9)). A joint estimate over exponents
≥ 7 assumes truncated Vojta as specified in the paper. Neither finiteness
nor nonexistence of primitive solutions is claimed.

## Verification

The geometric proof is in the paper, using the C++ and Python computation
below. Lean checks the numerical contact inequalities and congruences in
Section 2, the Burnside total, and the final wild-index exclusion in
Section 6. It does **not** formalize the geometry, the section enumeration
or the arithmetic application.

From the repository root:

```sh
lake build SepticQuadrics
lake env lean -t0 -DwarningAsError=true papers/septic-quadrics/Audit.lean
lake env leanchecker --fresh SepticQuadrics
```

The [audit](Audit.lean) inspects the local module and allows only
`propext`, `Classical.choice`, and `Quot.sound` in the axiom closure.

### Exhaustive check

Run with Python 3 and SymPy, GNU g++ with AVX2, and bash with GNU xargs.
Keep assertions enabled (no `-DNDEBUG`, no Python optimization).
The commands use a fresh temporary directory for their output. Set
`-P8` lower if appropriate; leave the shard count at eight to reproduce
the individual totals.

```bash
set -euo pipefail
d="$PWD/papers/septic-quadrics/certificate"
cd "$(mktemp -d)"
python3 "$d/prepare.py" >factors
g++ -O3 -std=c++17 -mavx2 "$d/run.cpp" -o go
seq 0 7 | xargs -n1 -P8 bash -c './go "$0" 8 <factors >res"$0" 2>log"$0"'
for i in {0..7}; do tail -1 "log$i"; done
cat res? | python3 "$d/classify.py"
```

| shard | tested | retained |
|---:|---:|---:|
| 0 | 13,667,521 | 122 |
| 1 | 13,903,065 | 17 |
| 2 | 14,332,360 | 21 |
| 3 | 13,056,587 | 6 |
| 4 | 13,305,921 | 13 |
| 5 | 13,010,541 | 13 |
| 6 | 13,737,452 | 18 |
| 7 | 13,569,250 | 12 |
| total | 108,582,697 | 222 |

* [prepare.py](certificate/prepare.py) outputs the factors for Section 4.
  The entries in each row are the degree followed by coefficients in
  ascending order. The first row gives the number of factors.
* [run.cpp](certificate/run.cpp) enumerates projective quadrics, keeping
  the lexicographic maximum under the 24 permutations after normalization.
  The shard is the sum of the last three coefficients modulo 8.
  Each output row is `7 2` followed by the coefficients of
  `w² zw z² yw yz y² xw xz xy x²`, in that order.
* Sixteen sections are tested at a time in the quotient of Section 4.
  Each convolution for a power of the quadric or matrix entry sums at
  most ten products of residues. During elimination, each of the 20
  pivot rows gives at most nine contributions per entry of size at most
  110, after reduction. Thus the input to `vmod` is below 32768.
  Multiplication by 5958 with a 16-bit right shift is then exact for
  division rounded down by 11, since 5958·11 = 65538. In the byte
  operations, table entries are at most ten, sums at most twenty before
  reduction, and dot products at most 3600. Padding lanes are zero.
* After determinant and reciprocity tests the full scalar Koszul
  calculation in [frobenius.hpp](certificate/frobenius.hpp), shared
  with [the preceding section sieve](../septic-sections/certificate),
  recomputes the characteristic polynomial before testing the factors.
  The vector and scalar polynomials are compared coefficient by coefficient.
  The first 256 entries in the stream of each shard also bypass the
  prefilters for this comparison.
* [classify.py](certificate/classify.py) checks the Burnside count, all
  retained ranks and plane supports (over the quadratic extension when
  needed), the two exceptional forms and the squarefree restriction to
  the conic. It separately checks the rational quartic kernels and
  discriminants of Section 3.
