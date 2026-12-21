<!-- 307 algebra -->
# Four-copy phase detection on a conic

AxelHu, with Codex · Preprint 307 · [PDF](paper.pdf) · [TeX](paper.tex)

Each of the labelled points on a conic sends its value to two parties.
How many copies of the resulting state reveal a quadratic phase?
Five and six sites always take three copies. At seven, moving a single
point can change the minimum from four to five.

* We give exact projective tests at seven and eight sites. At eight
  sites four families of cross-ratios work. At seven sites there are
  also two repeated-root cases. We determine the frequencies to two
  terms and characterize an exceptional orbit involving fifth roots.
* At five sites, 720 effective wirings give the same ratio for every
  nonzero scalar. The other 2160 separate the square classes. The paper
  counts the two possible Gauss sums and uses the Paley four-clique
  formula to determine the distribution across five-site sets.
* For any scalar linear code with at most $r$ agreements between distinct
  words, an effective quadratic test on $m$ copies has just one free
  parameter besides translation if $n>\max((m-1)r,m(r-1)+2)$.
  The length threshold is sharp. At $n=m(r-1)+2>(m-1)r$, the only
  extra possibility is a plane with defect $cuv$.

## Verification

The [ConicDetection library](../../formal/ConicDetection.lean) uses the permutation moments
of [preprint 303](../phase-detection/README.md). It works over finite fields of
odd characteristic with a primitive additive character. The individual
polynomial criteria also hold over infinite fields of characteristic
different from two. In Lean, `none` denotes infinity and `some t` a
finite point. `Four.forward` lists input-to-output permutations as in
the paper. `Four.wire` uses their inverses, as required by the moment
definition.

| Modules | Verified results |
|---|---|
| Saturation, Rigidity, Frequency | With agreement at most $r$, a detecting pair of $m$ rows requires $n\le mr$. For $n>2r$ in odd characteristic no permutation occurs $r$ times. At $n=mr$, $m\ge3$, $r>0$, the original matching space modulo translations is a line and the defect is a nonzero scalar times a square. |
| NoRepeats, Pencil, NearRigidity, NearValues | The sufficient length bounds for line rigidity, including a root-count version for general row statistics. The original moment at seven sites. |
| BoundaryCells through BoundaryWiring, BoundaryMoment | Two independent solutions modulo translations force identical wirings, exactly two full cells per column, a split plane and the ratio $1/q$. |
| Five through FiveMoments | The five-site equivalence, the counts 720 and 2160, both linear parametrizations and the values of their moments. |
| Conic, Values, ThreeRows, Six | The lower bound, exact saturated moment and ratio modulus, explicit three-row witnesses, and exactly 720 effective six-site wirings. |
| Layouts through Classification | Normal forms, necessary equations for all five layouts, impossibility of N and four polynomial witnesses. The I witness is divided by $L=c+(c-2)e$ relative to the paper. |
| Projective, Change, CrossRatio, Reduction | Homogeneous normalization including infinity, the determinant-square scaling law for the defect, and `Four.cross_ratio_iff` for each layout in arbitrary coordinates. |
| Seven, Tangencies, Pentagon | Sufficiency of deleting a point or using either repeated-root chart, rational parametrizations of both tangencies, and the explicit J extension with its fifth-root obstruction. |
| Harmonic, Parameters, Counts, HarmonicOrders, EightBound | Exact marked harmonic probability $3/(q-2)$, chart cardinalities in terms of the normalized loci, 128 orders of a marked harmonic partition, and the finite upper bound $128G_8\le(q+1)q(q-1)(q^3+384q^2)$. |

The [statement file](Statement.lean) checks the main interfaces.
The eight-site criterion and the finite upper bound have no
permutation-enumeration assumption. [OrbitCases](../../formal/ConicDetection/OrbitCases.lean)
and [Orbit](../../formal/ConicDetection/Orbit.lean) verify the five
orbits by kernel reduction. The matching-space results do not require
a computer algebra oracle.

Necessity on seven sites, the exclusion of all other extensions in
the fifth-root example, sharpness constructions, the splitting lemma,
the whole-conic construction, the finer square-class counts and the
asymptotic expansions use paper proofs and finite certificates.
The [audit](Audit.lean) checks every declaration in the new library.

From the repository root, with its pinned Lean and Mathlib, run

```sh
lake build ConicDetection
lake env lean -t0 -DwarningAsError=true papers/conic-detection/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/conic-detection/Audit.lean
lake env leanchecker -v ConicDetection
```

## Verify the finite certificates

From the project root, with Python 3.9 or newer and assertions enabled,
run

```sh
python3 -B tools/check_conic_detection.py
python3 -B tools/check_conic_rigidity.py
python3 -B tools/check_conic_signs.py
```

The [verifier](../../tools/check_conic_detection.py) uses only the
standard library. It checks the five permutation orbits and their
stabilizers, all three- and four-row identities by exact interpolation,
the finite specializations for the counting arguments, and the
cyclotomic norm calculation. It also checks the examples with minimum
orders four and five. The general proofs and the interpolation degree
bounds are in the paper. The script ends with `All certificates passed.`

[The rigidity checks](../../tools/check_conic_rigidity.py) compute ranks
and phase coefficients for fourteen sharpness examples and the two
kinds of five-site wiring in two fields. [The sign checks](../../tools/check_conic_signs.py)
compare 21600 direct eliminations to the bracket formula and check the
population counts for all 44 primes congruent to 1 modulo 4 below 502.

## Test a configuration

Use distinct representatives `None, 0, ..., p-1`, where `None` stands
for infinity and `p` is a prime at least seven. From the project root
one can run

```sh
PYTHONPATH=tools python3 -B - <<'PY'
from check_conic_detection import classify
base = (1, 2, 3, 4, 6, 8, 24)
print(classify(base + (12,), 31))
print(classify(base + (16,), 31))
print(classify((None, 0, 1, 24, 76, 96, 78), 101))
PY
```

A nonempty result means the minimum is four. An empty result gives a
lower bound of five. For eight sites the entries count normalized
orders in each chart. Multiply by 9, 72, 96 and 6 for H, I, J and K
respectively and sum to count effective labelled wirings. The first
example has 128 H orders and 16 I orders, giving 2304 wirings.

For seven sites H counts harmonic four-subsets. I, K, Ja, Jd and Je
count orders with a distinct eighth point for the indicated deletion.
I67 and J67 record the double-root tests. The last example has four I67
orders and no extension. These seven-site counts are not wiring counts.

## Typeset

Two passes of `pdflatex -no-shell-escape -halt-on-error paper.tex`
in this directory resolve the cross-references. The source has an
inline bibliography and requires no external data.
