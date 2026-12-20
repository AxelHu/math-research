# Extremal laws for unrestricted windows on rotating slices

[Paper](paper.pdf) · [TeX](paper.tex) · [Reader statements](Statement.lean) · [Axiom audit](Audit.lean) · [Lean entry](../../../../formal/SliceOscillations/Extrema.lean)

This supplement to [Preprint 194](../../paper.pdf) uses the
[distribution law](../paper.pdf), [moving window law](../orbit/paper.pdf)
and [simultaneous returns](../visits/paper.pdf).
All results hold on one full set of observations. Choose an angle outside
a null set, then an offset outside a set of zero length in its projection.
The record at level $i$ counts distinct words, retaining multiplicity at
projected overlaps, then multiplies by $(125/169)^i$ and divides by the
projected density at that offset.

## What varies in each statement

Fix a continuous function of the present direction and a finite number
of coordinates of the record. For a window of length $n$, average the
function over $n$ consecutive times with the same tuple of nonnegative
lags. The tuple can vary with $n$. Any lag can be larger than $n$, and
lags may repeat. Two target means are important.

* $J$ averages over the direction using the projection lengths at the
  corresponding shifted directions as coordinates. It depends on the
  lag tuple.
* $Z$ averages over the direction using zero for all coordinates.

If the function is nondecreasing in its nonnegative coordinates, all
block averages lie in $[Z-ε,J+ε]$ once $n$ is large enough, uniformly
over **all starts and all lag tuples**. Every point of $[Z,J]$ is
attained up to $ε$ at arbitrarily late starts for every such $n$ and
every tuple. The order of choices matters here. The approximating start
can depend on $n$, the lag tuple, the desired value and a prescribed lower
bound. For one coordinate the limiting interval is $[0,\bar\ell]$, where
$\bar\ell$ is the angular mean projection length.

Every continuous test obeys two quantitative error bounds. The upper
bound uses the deficit of the sum of the coordinate means from
$d\bar\ell$ and the lower bound uses the sum itself. These estimates
give simultaneous approximation of the respective targets for any
finite list of continuous tests. In particular one start approximates
both the centered angular covariance and twice the covariance loss at
a given lag. Another gives the pair $(\bar\ell^2,0)$.

Joint strict exceedances satisfy the same interval law when each
threshold has zero angular level mass and some threshold is positive.
The latter hypothesis matters for the zero endpoint. Every count is
positive at a point in the actual projection. Levels strictly above
the essential supremum of angular length have frequency tending to
zero uniformly over starts.

## Lean verification

The [modules](../../../../formal/SliceOscillations/Extrema) prove all
five numbered results.

| Modules | Purpose |
| --- | --- |
| `UpperEnvelope`, `Excess`, `TailOrder` | Continuous majorants with small mean excess and eventual domination |
| `BlockMath`, `Crossing` | Translating a block and reaching intermediate values |
| `TestBounds`, `CompareTarget`, `Lower`, `Upper`, `Range` | Uniform estimates and the full interval |
| `Ramp`, `Intersections`, `AngularEvents`, `Margins`, `HighWindows`, `HighRange` | Simultaneous strict exceedances |
| `SumTest`, `Compensation`, `PaidBounds`, `Defect`, `Rigidity`, `Simultaneous` | Quantitative error and joint attainment for general continuous tests |
| `Single`, `PairTests`, `PairReadout`, `Main` | Scalar and two-point observables, joint full set |

From the repository root run

```sh
lake build +SliceOscillations.Extrema
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/extrema/Statement.lean
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/extrema/Audit.lean
lake env leanchecker -v SliceOscillations.Extrema.UpperEnvelope \
  SliceOscillations.Extrema.Excess \
  SliceOscillations.Extrema.TailOrder \
  SliceOscillations.Extrema.BlockMath \
  SliceOscillations.Extrema.Crossing \
  SliceOscillations.Extrema.TestBounds \
  SliceOscillations.Extrema.CompareTarget \
  SliceOscillations.Extrema.Lower \
  SliceOscillations.Extrema.Upper \
  SliceOscillations.Extrema.Range \
  SliceOscillations.Extrema.Ramp \
  SliceOscillations.Extrema.Intersections \
  SliceOscillations.Extrema.AngularEvents \
  SliceOscillations.Extrema.Margins \
  SliceOscillations.Extrema.HighWindows \
  SliceOscillations.Extrema.HighRange \
  SliceOscillations.Extrema.SumTest \
  SliceOscillations.Extrema.Compensation \
  SliceOscillations.Extrema.PaidBounds \
  SliceOscillations.Extrema.Defect \
  SliceOscillations.Extrema.Rigidity \
  SliceOscillations.Extrema.Simultaneous \
  SliceOscillations.Extrema.Single \
  SliceOscillations.Extrema.PairTests \
  SliceOscillations.Extrema.PairReadout \
  SliceOscillations.Extrema.Main \
  SliceOscillations.Extrema
```

The replay selects all 27 new modules. The audit examines 227 declarations
including 187 proof constants. Nine reader statements give the observed
quantities explicitly.
