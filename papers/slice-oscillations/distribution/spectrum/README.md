# Spectral bands and slow returns on rotating slices

[Paper](paper.pdf) · [TeX](paper.tex) · [Reader statements](Statement.lean) · [Axiom audit](Audit.lean) · [Lean entry](../../../../formal/SliceOscillations/Spectrum.lean)

This note continues the [window and covariance laws](../paper.pdf) for
[Preprint 194](../../paper.pdf). It includes formal proofs of the spectral
statements in the preceding supplement and extends the return estimates
to whole intervals of phase distances. A typical observation uses
Lebesgue almost every real angle followed by length almost every offset
in the actual projected attractor. The count retains each overlapping word.

## Main results

* A single observation gives the Fourier–Bohr limits at every frequency.
  The observed lag covariance is the transform of a pure point measure.
  Only fourth harmonics of the underlying rotation can carry mass.
* The centered measure has perfect support, with zero in the support
  and zero mass at zero. The sum of square roots of atom masses diverges
  on each neighbourhood of a support point. An analogous localization
  holds in products of arbitrarily many circles, by cutting down a
  finite set of coordinates. Every residue class containing a nonzero
  angular Fourier coefficient has divergent absolute sum.
* Put $D_U(t)=\sum_{j\alpha\in U}w_j(1-\cos jt)$ for a band $U$
  meeting the support in its interior. For every absolutely summable
  real sequence $b$, infinitely many integers $r$ satisfy
  $2^{r+1}D_U(t)>b_r^2$ throughout the interval of angular distances
  $[\pi/2^{r+1},3\pi/2^{r+2}]$. The selected positive lags have
  density $2^{-r-2}$ and bounded gaps for each fixed $r$.
* This excludes bounds by $|t|^{1+\eta}$ or by
  $|t|/(1+r)^{2+\eta}$ up to any fixed factor for $\eta>0$.
  Also $D_U(t)/|t|^2$ tends to infinity along every nonzero return.
  The integral of $\sqrt{D_U(t)/t}/t$ diverges on every interval
  $(0,\delta]$.

The proof uses the residual zero directions of the actual grid.
Any absolutely summable combination of angular translates that is
nonzero on a set of positive measure has no continuous representative.
All its summands vanish continuously on a common dense set. Autocorrelations of short arcs supply localized
multipliers. Within each dyadic shell of integers the cosine loss is at
least one throughout the specified interval.

## Lean verification

The [modules](../../../../formal/SliceOscillations/Spectrum) prove
Proposition 1, Theorem 2 and Corollaries 3 and 4. The file
[Statement.lean](Statement.lean) exposes the count formula, centered
Fourier coefficients and the quantifiers over angles, offsets, bands,
frequencies and return phases. The formal Dini conclusion states
nonintegrability of a nonnegative measurable function.

| Modules | Purpose |
| --- | --- |
| `Polynomials`, `Geometric`, `Modulated`, `FourierBohr`, `QuarterTurn` | Simultaneous limits and symmetry of the 169 digits |
| `Residual` through `Localization`, `Arithmetic`, `Strict` | Translated filters, local divergence, strict lower covariance endpoint |
| `Centered`, `Atoms`, `PerfectSupport`, `SpectralIdentity` | Exact centered spectral measure and support |
| `Radians`, `Loss`, `Quadratic` | Uniform convergence and all-return obstruction |
| `Dyadic`, `ShellEnergy`, `Annuli`, `PowerEnvelope`, `LogEnvelope` | Entire annuli and quantitative consequences |
| `Radial`, `LagWindows`, `Dini` | Exact lag densities, bounded gaps and integral divergence |

From the repository root use the existing toolchain.

```sh
lake build +SliceOscillations.Spectrum
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/spectrum/Statement.lean
lake env lean -DwarningAsError=true papers/slice-oscillations/distribution/spectrum/Audit.lean
lake env leanchecker -v SliceOscillations.Spectrum.Residual \
  SliceOscillations.Spectrum.Filters \
  SliceOscillations.Spectrum.Coefficients \
  SliceOscillations.Spectrum.Multiplier \
  SliceOscillations.Spectrum.Parseval \
  SliceOscillations.Spectrum.Band \
  SliceOscillations.Spectrum.Cut \
  SliceOscillations.Spectrum.Localization \
  SliceOscillations.Spectrum.Arithmetic \
  SliceOscillations.Spectrum.Strict \
  SliceOscillations.Spectrum.Centered \
  SliceOscillations.Spectrum.Atoms \
  SliceOscillations.Spectrum.PerfectSupport \
  SliceOscillations.Spectrum.SpectralIdentity \
  SliceOscillations.Spectrum.Polynomials \
  SliceOscillations.Spectrum.Geometric \
  SliceOscillations.Spectrum.Modulated \
  SliceOscillations.Spectrum.FourierBohr \
  SliceOscillations.Spectrum.QuarterTurn \
  SliceOscillations.Spectrum.Radians \
  SliceOscillations.Spectrum.Loss \
  SliceOscillations.Spectrum.Quadratic \
  SliceOscillations.Spectrum.Dyadic \
  SliceOscillations.Spectrum.ShellEnergy \
  SliceOscillations.Spectrum.Annuli \
  SliceOscillations.Spectrum.PowerEnvelope \
  SliceOscillations.Spectrum.Radial \
  SliceOscillations.Spectrum.LagWindows \
  SliceOscillations.Spectrum.LogEnvelope \
  SliceOscillations.Spectrum.Dini \
  SliceOscillations.Spectrum
```

The replay explicitly selects all 31 modules. The separate audit
examines all 342 declarations including 282 proof constants.

## Finite certificates

Run the [integer interval calculation](finite.py) from this directory
with Python 3.10 or later and its standard library.

```sh
python3 finite.py | diff -u finite.txt -
```

The [reference output](finite.txt) certifies the first 131072 lags and
checks the first 256 by direct complex integer powers. It gives explicit
sufficient block lengths valid for **every** starting phase at levels
0 through 12. It sorts the orbit by certified half-circle signs and
horizontal coordinate comparisons, then bounds each circular gap via
positive cross products and repeated angle doubling. These finite
certificates prove Proposition 5 separately from Lean. The phase check
does not evaluate the infinite spectral series.
