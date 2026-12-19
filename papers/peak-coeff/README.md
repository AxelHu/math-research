<!-- 163 geometry -->
# Peak counting and dimension deficits of large convolution powers

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PeakCoeff.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $\mu$ be a non-Rajchman self-similar probability in its affine span of dimension $d$. Write $\theta$ for the Fourier limsup, $\ell$ for the positive generator of the logarithmic contraction group and $M$ for the number of extremal frequency orbits, counting both signs. At fixed $0<q<\infty$ the leading term in either mesh dimension deficit of $\mu^{*m}$ is $qM\theta^{2m}/(2\ell)$. At order infinity it is $\beta_m\theta^m/\ell$. For the middle-third Cantor law $\beta_m$ is $2$ for even $m$ and $\sqrt 2$ for odd $m$.

Theorem 1.3 gives a single relative estimate with exponentially small error for every $q\ge q_0>0$, including $q$ varying with $m$ and the infinite endpoint. The crossover at $q$ of order $\theta^{-m}$ is governed by the pressure of the peak waves. The limit in mesh size is taken first. This refines the root limits of [paper 161](../peak-flat/).

For two equally weighted digits in base $s\ge3$ the endpoint coefficients are $2$ and $2\cos(\pi/(s+1))$. The two pressures are strictly ordered for every positive argument. Section 7 determines the exact interval of phases for the alternating optimum. Section 8 describes the onset beyond its endpoint, including a periodic correction, the intervals of optimality of the long odd cycles and the smaller gaps between consecutive intervals.

## Verification

The [entry point](../../formal/PeakCoeff.lean) imports five groups of results. The [statement file](Statement.lean) lists the Lean declarations. The library builds on [PeakFlat](../../formal/PeakFlat.lean) and its [proofs for the original self-similar law](../../formal/PeakFlat/Bridge/).

- [PeakCoeff](../../formal/PeakCoeff/) proves isolation and envelope estimates under their displayed hypotheses. For the actual phased ternary sums it proves the two extremal limits, existence of the integral pressures and strict separation at every positive argument. See `PeakCoeff.cantor_wave_laws` and `PeakCoeff.strict_phase_separation`.
- [PeakLink](../../formal/PeakCoeff/Link/ActualLocalization.lean) starts from a positive-height self-similar probability with one translation zero. It derives peak localization, the finite orbit structure, periodic phases, arithmetic approximation, prefix profiles and frequency-shift estimates.
- [PeakDigits](../../formal/PeakCoeff/Digits/) treats two-digit laws, classifies their peaks and obtains the equal-weight phases, extremal averages and ternary pressure comparison.
- [PeakWindow](../../formal/PeakCoeff/Window/ClosedUniqueness.lean) proves the exact closed phase interval and uniqueness of its maximizing invariant probability, including at the endpoints. [HalfWidth](../../formal/PeakCoeff/Window/HalfWidth.lean) gives the large-base limit of the scaled half-width.
- [PeakEscape](../../formal/PeakCoeff/Escape/) proves the periodic concatenation formulas, the existence of crossings arbitrarily near the endpoint where a mixed cycle strictly improves on both pure competitors, and a necessary insertion test for optimality.

The comparison between the smoothed increments, pressure and dimension deficits in the general system remains a manuscript proof. Other manuscript arguments include the general-base strict pressure comparison and higher expansion, the asymptotic onset and the sufficiency of the long-cycle optimality tests. A mixed-cycle improvement at a crossing does not assert that this mixed cycle is the global maximizer.

From the repository root run

~~~sh
lake build PeakCoeff
lake env lean -t0 -DwarningAsError=true papers/peak-coeff/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/peak-coeff/Audit.lean
lake env leanchecker -v PeakCoeff
lake env leanchecker --fresh -v PeakCoeff
~~~

## Independent calculations

The following checks do not supply any Lean hypotheses. The first three use the Python standard library. The carry computation also uses NumPy and mpmath.

- [Pressure](../../tools/check_peak_pressure.py) uses rational enclosures for a trial polynomial, its residual, the omitted tails and logarithms. It encloses pressure differences.
- [Window](../../tools/check_peak_window.py) bounds the critical angles and evaluates periodic sums on both sides with outward integer intervals.
- [Escape](../../tools/check_peak_escape.py) compares insertion roots and evaluates pure and mixed competitors directly on the circle.
- [Carry](../../tools/check_peak_carry.py) computes integer carry counts followed by numerical spectral estimates. The floating point results are diagnostics.

~~~sh
python3 tools/check_peak_pressure.py
python3 tools/check_peak_window.py
python3 tools/check_peak_escape.py
python3 tools/check_peak_carry.py
~~~
