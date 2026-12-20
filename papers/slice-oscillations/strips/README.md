# Narrow strips and uniform covering estimates for Gaussian slices

[Paper](paper.pdf) · [TeX](paper.tex) · [Reader statements](Statement.lean) · [Axiom audit](Audit.lean) · [Lean entry](../../../formal/SliceOscillations/Strips.lean) · [Finite check](verify_strips.py)

This supplement to [Preprint 194](../paper.pdf) uses the
planar Gaussian grid of Preprint 168. The
[phase-labelled limit records](../distribution/paths/paper.pdf)
provide one application.

## Uniform estimates

Fix any projection direction, real offset and subset $U$ of the plane.
Let $A_n(U)$ count every address cell meeting the slice inside $U$.
Distinct words contribute separately even if their projections overlap.
For $\lambda=36400^{1/6}$ and $s=\log\lambda/\log125$, every base
level $n$ and every refinement depth $k$ satisfy

$$
 A_n(U)\le A_{n+k}(U),\qquad
 A_{n+2}(U)\le52A_n(U),\qquad
 A_{n+k+1}(U)\le13\lambda^k A_n(U).
$$

The factor 13 is attained for one step. The rate and the two-step
bound are upper estimates. The subset $U$ need not be measurable.

For $0<\delta\le R$, the part of any slice in a closed $R$-ball can
be covered by at most $13\lambda(R/\delta)^s$ closed $\delta$-balls,
with centres inside that part. This is an Assouad covering inequality.
In the diameter convention, its full slice has Hausdorff measure at
exponent $s$ at most $25^s 13/\lambda$.

For the normalized samples of Preprint 194, all their phase-labelled
limit records, and all angular projection-length records, positivity
of a single coordinate implies positivity of the entire record. The
reader statement specifies both ratio inequalities. It uses the real
conversion of the extended Radon–Nikodym density, which equals zero at
infinite density, together with Lean's zero-division convention.

## Lean verification

The [modules](../../../formal/SliceOscillations/Strips) prove the four
numbered results, including the explicit covering inequality. They
use an integer inequality for the sixth power of the count and pass
to real exponents only at the covering step.

| Modules | Main role |
| --- | --- |
| `Tail`, `Scale`, `Coordinates`, `Rows` | Common strip width and row differences |
| `Pigeon`, `Heavy`, `Six`, `Separated`, `Medium`, `Thin` | Slope restrictions and caps |
| `Fold`, `RotationLaw`, `Matrix`, `Exclusion`, `Third` | Neighbour and return exclusions |
| `Children`, `TwoSteps`, `Weights`, `Transition`, `Growth`, `Sharp`, `Rate` | Branching, six-state weights and sharp one-step example |
| `Local`, `Scales`, `Spacing`, `Cover`, `Fibres` | Arbitrary subsets, two radii and Hausdorff measure |
| `Samples`, `Records`, `Lengths`, `Main` | Normalized observations, coordinatewise limits, integration and final statements |

From the repository root run

```sh
lake build +SliceOscillations.Strips
lake env lean -DwarningAsError=true papers/slice-oscillations/strips/Statement.lean
lake env lean -DwarningAsError=true papers/slice-oscillations/strips/Audit.lean
lake env leanchecker -v SliceOscillations.Strips.Tail \
  SliceOscillations.Strips.Scale \
  SliceOscillations.Strips.Pigeon \
  SliceOscillations.Strips.Children \
  SliceOscillations.Strips.Coordinates \
  SliceOscillations.Strips.Rows \
  SliceOscillations.Strips.Heavy \
  SliceOscillations.Strips.Fold \
  SliceOscillations.Strips.RotationLaw \
  SliceOscillations.Strips.Thin \
  SliceOscillations.Strips.TwoSteps \
  SliceOscillations.Strips.Six \
  SliceOscillations.Strips.Separated \
  SliceOscillations.Strips.Medium \
  SliceOscillations.Strips.Matrix \
  SliceOscillations.Strips.Exclusion \
  SliceOscillations.Strips.Third \
  SliceOscillations.Strips.Weights \
  SliceOscillations.Strips.Transition \
  SliceOscillations.Strips.Growth \
  SliceOscillations.Strips.Sharp \
  SliceOscillations.Strips.Rate \
  SliceOscillations.Strips.Fibres \
  SliceOscillations.Strips.Samples \
  SliceOscillations.Strips.Records \
  SliceOscillations.Strips.Lengths \
  SliceOscillations.Strips.Local \
  SliceOscillations.Strips.Scales \
  SliceOscillations.Strips.Spacing \
  SliceOscillations.Strips.Cover \
  SliceOscillations.Strips.Main \
  SliceOscillations.Strips
```

## Independent finite calculation

Run the following command in this paper directory using Python 3.10
or later, with assertions enabled.

```sh
python3 verify_strips.py
```

The script checks all 8,192 row subsets, the integer weights and
the products of the independent strip capacities up to depth twelve.
It checks every rational breakpoint as well as a point inside each
open interval. There are 4,838 cuts and 9,675 test points in total.
It uses a common normalized strip width $39/200$ and ignores
compatibility of the offsets from one level to the next. The resulting
table is an external calculation. None of the Lean proofs use its
output.
