# Moving windows and singular lag averages on rotating slices

[Paper](paper.pdf) · [TeX](paper.tex) · [Reader statements](Statement.lean) · [Axiom audit](Audit.lean) · [Lean entry](../../../../formal/SliceOscillations/Orbit.lean)

This supplement to [Preprint 194](../../paper.pdf) builds on the
[fixed-window laws](../paper.pdf) and the [local spectrum](../spectrum/paper.pdf).
A typical observation uses Lebesgue almost every angle followed by
length almost every offset in the actual projection. At an overlap the
observation includes each distinct word. The normalized count is
$a_i=(125/169)^i A_i(x,y)/f_x(y)$.

## Moving windows

For a continuous test on the current direction and a fixed number of
time coordinates, the empirical mean on $[s,s+n)$ approaches the angular
mean for the same tuple of lags. The estimate is uniform over all starts
and lag tuples satisfying $s+l_j\le An$ for every coordinate. The
integer $A$ is fixed. The angular mean can change with the tuple as $n$
grows. At dimension zero every start is allowed.

For any prescribed direction and tolerance, every fixed finite pattern
of near-zero counts occurs with positive lower frequency on all long
blocks with $s\le An$. The positive bound is independent of $A$. For a
fixed tolerance strictly between zero and the mean projection length,
the first start of a length-$n$ run divided by $n$ tends to infinity.

## Singular lag averages

Write $E_{n,s}(k)$ for half the empirical mean of
$(a_{s+i+k}-a_{s+i})^2$ over $0\le i<n$ and let $t_k=k\alpha$,
where $\alpha=-\arg(-117+44i)$. For any neighbourhood $V$ of zero,
the average over $r\le k<r+m$ of
$\mathbf 1_V(t_k)\sqrt{E_{n,s}(k)}/|t_k|_{\mathbb T}^{3/2}$
tends to infinity as $n,m$ grow, uniformly when $s+r+m\le An$.
The term at the exact zero phase is defined as zero. The average is
divided by $m$, including every tested lag. Each target lower bound
has two thresholds. Above both thresholds the estimate applies to all
admissible pairs of lengths, including $n=m$ and $s=r=0$.

For angular energies the result holds within every spectral band
containing a neighbourhood of a support point, uniformly for all
starting phases. The result for actual observed increments uses the
full band. No assumption of a uniform additive error after singular
weighting is made. The continuous lower test absorbs an additive error
before applying the weight.

## Lean verification

The [modules](../../../../formal/SliceOscillations/Orbit) prove Theorems
1 through 3 and the moving covariance and increment formulas. The final
section of the paper deduces failure for unrestricted starts directly
from Theorem 2. All results for typical observations use the same
full set supplied by `Main.all`. The last reader statement also gives
the reduction for any bounded nonnegative sequence with the specified
fixed-window law.

| Modules | Purpose |
| --- | --- |
| `NetLaw`, `ContinuousWindows` | Uniform rotation averages with compact parameters |
| `Approximation`, `Ranges`, `WindowError`, `GrowingWindows` | Clipped angular approximations and control of moving blocks |
| `VanishingWindows`, `FrequentRuns`, `Escape` | Common continuity zeros, prescribed directions and first occurrences |
| `MovingPairs` | Uniform covariance and half-square increment limits |
| `Truncation`, `InfiniteMean`, `UniformOrbit`, `LocalOrbit` | Angular divergence under localized continuous tests |
| `Stable`, `BlockEstimate`, `Main` | Transfer to actual observed blocks on one full set |

From the repository root run

```sh
lake build +SliceOscillations.Orbit
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/orbit/Statement.lean
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/orbit/Audit.lean
lake env leanchecker -v SliceOscillations.Orbit.Truncation \
  SliceOscillations.Orbit.InfiniteMean \
  SliceOscillations.Orbit.UniformOrbit \
  SliceOscillations.Orbit.LocalOrbit \
  SliceOscillations.Orbit.Stable \
  SliceOscillations.Orbit.NetLaw \
  SliceOscillations.Orbit.Approximation \
  SliceOscillations.Orbit.Ranges \
  SliceOscillations.Orbit.ContinuousWindows \
  SliceOscillations.Orbit.WindowError \
  SliceOscillations.Orbit.GrowingWindows \
  SliceOscillations.Orbit.MovingPairs \
  SliceOscillations.Orbit.BlockEstimate \
  SliceOscillations.Orbit.VanishingWindows \
  SliceOscillations.Orbit.FrequentRuns \
  SliceOscillations.Orbit.Escape \
  SliceOscillations.Orbit.Main \
  SliceOscillations.Orbit
```

The replay selects all 18 new modules. The audit checks 136 declarations
including 102 proof constants. The nine reader statements give the
observables and quantifiers explicitly.
