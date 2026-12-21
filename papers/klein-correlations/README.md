<!-- 319 algebra -->
# Four-question XOR games and the Klein obstruction to exponential decay

AxelHu, with Codex · Preprint 319 · [PDF](paper.pdf) · [TeX](paper.tex)

This paper answers the support classification question in
[Tang et al., §5](https://arxiv.org/abs/2608.11139v1). Up to relabeling,
the Klein table is the only subset of the four-question cube on which an
integer incidence relation can fail to have an ordered lift.

| Question on a nonempty subset of the cube | Criterion |
| --- | --- |
| Every integer relation has an ordered lift | The support differs from the Klein table |
| Scalar power bound for the uniform law or a fixed positive atom floor | The support differs from the Klein table |
| Scalar power bound for all laws, including zero masses | The support contains no Klein subtable |

Theorem 6.1 gives two-sided exponential estimates for arbitrary varying
phases and laws. On every strict enlargement of the Klein table in the
cube, the best exponent under atom floor τ has order τ as τ tends to zero.
Section 5 shows why the classification changes with five questions.
A fifth question at one site permits a ninth row preserving the uniform-law
failure. With five questions at two sites there is a ten-row circuit with
the same failure and no Klein subtable.

For four-player binary XOR games with at most four questions per player,
Corollary 7.1 compares the commuting, local-dimension-four and equatorial
losses at arbitrary clause weights. Proposition 7.2 gives the exact weighted
value in the rank-one case with an exact lift. Corollary 7.3 reduces the
minimum to one real variable. In an odd Klein game with one row of mass
p ≤ 1/8 and seven equal other weights, losing just the light row is
optimal for equatorial strategies exactly when p ≤ 1/50. Appendix A establishes the
shortest-word hypothesis on all non-Klein circuits of up to ten rows
using at most four questions per player. Its proof uses the
[companion paper](../klein-game/README.md) through eight rows and
[Tang et al., Theorem 3.1](https://arxiv.org/abs/2608.11139v1) for ternary
supports.

## Verification

Run from the repository root. The [Lean entry point](../../formal/KleinCorrelations.lean) imports 22 source modules. The [statements](Statement.lean) and [axiom audit](Audit.lean) are checked separately.

```sh
lake build KleinCorrelations
lake env lean -t0 -j1 -DwarningAsError=true papers/klein-correlations/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/klein-correlations/Audit.lean
lake env leanchecker -v KleinCorrelations
```

### What Lean proves

- [Word cancellation](../../formal/KleinCorrelations/Lifts.lean), [the antipodal argument](../../formal/KleinCorrelations/Angle.lean) and [loss bounds](../../formal/KleinCorrelations/Witness.lean) connect ordered lifts and obstruction parity to an explicit lower bound against commuting reflections. The [realification](../../formal/KleinCorrelations/Complex.lean) treats complex strategies.
- Starting from the [integer kernel condition](../../formal/KleinCorrelations/Integral.lean), the [phase minimum](../../formal/KleinCorrelations/Residual.lean) for odd signs needs no word. The [common minimum](../../formal/KleinCorrelations/Values.lean) uses an exact word and includes an explicit equatorial strategy on complex bitstrings. It covers arbitrary nonnegative weights, including zero, and gives the closed formula at proportional weights.
- The [four-factor group argument](../../formal/KleinCorrelations/Paired.lean) removes the third lower central subgroups from the obstruction under the stated subgroup hypotheses. The derivation of those hypotheses from the question partitions is in §4.

The full support classification, scalar estimates, one-variable evaluation and enumeration reductions are manuscript arguments. The finite calculations below are independent of the Lean build.

### Finite calculations

[check_klein_short.py](../../tools/check_klein_short.py) is the only program used in the proof of Theorem 4.2. Run it with Python 3.10 or later and the standard library.

```sh
python3 tools/check_klein_short.py
```

Expected counts are 31 pair types, 496 patterns, 115 preimages, 106 with
a rank drop, and four surviving complete sets. The script verifies that
all four sets are Klein tables. It uses arithmetic modulo 2, 4 and 10007.
The determinant bound showing that the last modulus computes rational
rank is in §4.7.

[check_klein_correlations.py](../../tools/check_klein_correlations.py) and [check_klein_ten.cpp](../../tools/check_klein_ten.cpp) are independent of the main support classification.
They check the short identities, the displayed examples, and the exact
length assertions for nine and ten rows in Appendix A.

```sh
python3 tools/check_klein_correlations.py
g++ -std=c++17 -O3 tools/check_klein_ten.cpp -o /tmp/check_klein_ten
/tmp/check_klein_ten
```

| Search | Weight candidates | Tuples tested | Tuples of required rank | Longest |
| --- | ---: | ---: | ---: | ---: |
| Nine rows | 218 | 65,646 | 41,008 | 36 |
| Ten rows, unit weights | 1 | 749,157 | 605,206 | 10 |
| Ten rows, other weights | 34,458 | 4,854,827 | 339,820 | 66 |

Both programs return words and verify them independently by
checking signed counts and adjacent cancellation. All calculations use
integer arithmetic. Keep Python assertions enabled.

To rebuild the paper, run twice from this directory.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
```
