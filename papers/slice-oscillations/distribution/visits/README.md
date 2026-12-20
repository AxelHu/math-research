# Simultaneous returns to small counts on rotating slices

[Paper](paper.pdf) · [TeX](paper.tex) · [Reader statements](Statement.lean) · [Axiom audit](Audit.lean) · [Lean entry](../../../../formal/SliceOscillations/Visits.lean)

This supplement to [Preprint 194](../../paper.pdf) uses the
[inverse coordinate theorem](../../averages/paper.pdf) and the
[moving window law](../orbit/paper.pdf). It proves the failure for
unrestricted starts discussed in the last section of the latter note
and strengthens the positive recurrence result.

## Simultaneous visits

An admissible observation has positive finite projected density
and the convergence of all bounded inverse interval counts. This
condition holds for almost every angle followed by length almost
every offset in the actual projection. Repeated words at projected
overlaps are counted separately.

* Fix the number of observations and an error tolerance. There is a
  common upper bound on the waiting time for all observations to
  have normalized count below tolerance while a reference direction
  visits a prescribed arc. The clocks can start at arbitrary separate
  indices after a finite initial interval. Only this initial interval
  depends on the observations.
* In particular take multiple copies of one observation. The frequency
  of simultaneous small counts with a prescribed direction has a
  positive lower bound on every sufficiently long block, uniformly in
  **all starts and all tuples of nonnegative lags**. For a waiting
  bound $B$ one can take the lower bound $1/(2(B+1))$.
* A separate proof from the moving window law alone gives a
  positive bound for any sequence satisfying that law on linearly
  shifted blocks. This proof uses a compact set of angular shifts
  and does not require the inverse interval hypothesis.

## Large values and late starts

The essential supremum of projection length is the exact supremum
of levels exceeded with uniform positive frequency on every family
of linearly shifted blocks. Frequencies above this threshold vanish.
The threshold itself is left undecided. The first occurrence of a
length-$n$ run of values below any positive level strictly less than
this essential supremum has starting index divided by $n$ tending
to infinity. The starting direction can be prescribed up to an
independent positive tolerance.

For every finite weighted increment statistic, arbitrarily late
starts make the sum arbitrarily small for all choices of phase set at
once. A diagonal sequence of such starts can exceed any prescribed
lower bounds and have starting angles tending to any direction.
The moving window theorem establishes divergence under the linear restriction.

## Lean verification

The [modules](../../../../formal/SliceOscillations/Visits) prove all
five numbered results. The independent reader statements include
the exact conditions on the family of observations.

| Modules | Purpose |
| --- | --- |
| `LocalControl`, `Targets`, `CommonGap` | Stable interval covers, simultaneous rotation and a uniform waiting bound |
| `Counting`, `Main` | Frequencies on all sufficiently long blocks |
| `ZeroBoxes`, `PositiveFloor`, `MovingVisits` | Angular lower bounds and their transfer using the moving window law |
| `HighCounts`, `Threshold`, `LateRuns` | Exact upper threshold and first occurrence |
| `ZeroLimits`, `Collapse` | Prescribed angles and small weighted statistics for all phase sets |

From the repository root run

```sh
lake build +SliceOscillations.Visits
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/visits/Statement.lean
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/visits/Audit.lean
lake env leanchecker -v SliceOscillations.Visits.LocalControl \
  SliceOscillations.Visits.Targets \
  SliceOscillations.Visits.CommonGap \
  SliceOscillations.Visits.Counting \
  SliceOscillations.Visits.ZeroBoxes \
  SliceOscillations.Visits.PositiveFloor \
  SliceOscillations.Visits.MovingVisits \
  SliceOscillations.Visits.HighCounts \
  SliceOscillations.Visits.Threshold \
  SliceOscillations.Visits.LateRuns \
  SliceOscillations.Visits.ZeroLimits \
  SliceOscillations.Visits.Collapse \
  SliceOscillations.Visits.Main \
  SliceOscillations.Visits
```

The replay selects all 14 new modules. The audit examines 90 declarations
including 69 proof constants. Eleven reader statements give the observed
quantities explicitly.
