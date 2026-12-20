# Time windows and recurrent correlations on rotating slices

[Paper](paper.pdf) · [TeX](paper.tex) · [Reader statements](Statement.lean) · [Axiom audit](Audit.lean) · [Lean entry](../../../formal/SliceOscillations/Distribution.lean)

This supplement to [Preprint 194](../paper.pdf) uses the
[simultaneous interval law](../averages/paper.pdf) and the
[absolute Cesàro estimate for exact hits](../transfer/paper.pdf).
The [Lean modules](../../../formal/SliceOscillations/Distribution)
retain every overlapping word. A typical observation uses Lebesgue
measure on real angles and then length restricted to the projected set.

## Results

Let $a_n=(125/169)^n A_n/f$, where $A_n$ is the exact hit count
and $f$ is the observed projection density. All finite windows of
$(a_n)$, jointly with the direction, have the statistics of projection
length observed along the angle rotation. One full set works for
every tuple of fixed nonnegative lags and every continuous test.
It includes unbounded tests since the sampled sequence stays bounded
at each such observation.

* `Distribution.Main.all` combines the scalar law, joint windows,
  limiting covariances, mean-square increments and recurrent lags.
* `Distribution.Main.constants` places the mean strictly below the
  essential supremum $H$ and identifies $H$ with the upper limit of
  the moving projection length at almost every angle. The common count
  intensity $C$ satisfies $H\le C$. Equality is left open.
* `Moments.Record` gives weak convergence, all moments and all
  continuity-set frequencies. The support includes zero without an
  atom there and ends at $H$. For each $b>H$ the levels with
  $a_n\ge b$ have density zero.
* `Rigidity.strict`, `Syndetic.almost_periods`, `LagRange.aperiodic`,
  `LagLaw.weak` and `Distribution.Main.lag_interval` give a second
  distribution over the lags. The covariance sequence has no positive
  period. Its uniform almost periods have bounded gaps, its mean is
  zero and its range is dense in an interval crossing zero.
* The spectral consequences in Corollary 4 through Corollary 7 are
  proved in the paper. They include the strict lower endpoint, the
  perfect support of the pure point spectrum, local divergence of
  the sum of square roots of spectral weights, and the obstruction
  to superlinear power bounds at near-periods. The Lean declarations
  in this directory cover Theorem 1, Proposition 2 and Theorem 3.
  [Spectral bands](spectrum/README.md) proves the spectral corollaries in Lean.

The averaged covariance is sampled first in the level variable at
a **fixed** lag. The second distribution takes the empirical law
of these limits over lags. No interchange of the limits is assumed.

## Reproduction

Use the repository's existing toolchain and dependencies.
From the repository root run

```sh
lake build +SliceOscillations.Distribution
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/Statement.lean
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/Audit.lean
lake env leanchecker -v SliceOscillations.Distribution.Returns \
  SliceOscillations.Distribution.AverageBound \
  SliceOscillations.Distribution.ErgodicMean \
  SliceOscillations.Distribution.Empirical \
  SliceOscillations.Distribution.Angles \
  SliceOscillations.Distribution.CountLaw \
  SliceOscillations.Distribution.LengthLaw \
  SliceOscillations.Distribution.Statistics \
  SliceOscillations.Distribution.Frequencies \
  SliceOscillations.Distribution.Clusters \
  SliceOscillations.Distribution.Endpoints \
  SliceOscillations.Distribution.Peak \
  SliceOscillations.Distribution.Moments \
  SliceOscillations.Distribution.Shift \
  SliceOscillations.Distribution.CompactTests \
  SliceOscillations.Distribution.Windows \
  SliceOscillations.Distribution.WindowLaw \
  SliceOscillations.Distribution.Process \
  SliceOscillations.Distribution.Correlation \
  SliceOscillations.Distribution.Balance \
  SliceOscillations.Distribution.Syndetic \
  SliceOscillations.Distribution.Rigidity \
  SliceOscillations.Distribution.LagRange \
  SliceOscillations.Distribution.Pairs \
  SliceOscillations.Distribution.LagLaw \
  SliceOscillations.Distribution.Main \
  SliceOscillations.Distribution
```

The checker explicitly selects all 27 modules. The reader statements
and axiom audit are separate files. The audit scans definitions and
proof constants in every module.

From the paper directory run the [finite calculation](finite.py)
with Python 3.10 or later and the standard library.

```sh
python3 finite.py | diff -u finite.txt -
```

The [reference output](finite.txt) records projected lengths of the
first two outer covers at 256 consecutive angles. The calculation
checks integer centers by two independent constructions, verifies the
nesting of lengths and keeps the endpoint corrections for finite
covariances. The sign at lag one changes between the two covers.
The computation cannot certify the limiting sign at any specified lag.
