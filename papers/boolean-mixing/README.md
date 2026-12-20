<!-- 189 probability -->
# The Boolean mixing law, its real zeros and its asymptotic expansions

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/BooleanMixing.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Interval calculation](../../tools/check_boolean_mixing.py)

The Boolean block coefficients in [Linear rank bounds and exact Boolean rates](../linear-rate/) determine a symmetric probability law. We prove that it is a mixture of the densities
$$
 B_m(x)=\frac{2m+1}{2m}\big(1-(2x-1)^{2m}\big),\qquad m\ge1,
$$
with strictly positive weight at every index. This follows from a sign rule, including an exact interval of vanishing coefficients, for products of two polynomial inputs.

All zeros of the Fourier transform are real and simple. The positive zeros satisfy $2\pi n<\xi_n<2\pi(n+1)$ for $n\ge1$, with $\xi_n-2\pi n\sim\pi/\log n$. We obtain equivalents for every fixed forward difference of the displacements. A single phase governs the crossing coefficient and every fixed derivative of the endpoint profile to all logarithmic orders.

Two errors in the Boolean potential and a Fourier integral have a common leading expansion. Gamma functions give all three corrections on a finer scale. The Legendre coefficients have strictly alternating divided differences. Two applications of convexity bound the remaining tail from the last two coefficients and one earlier coefficient. We obtain $3.12045488215477\le v_\infty\le3.12045488374632$. A fourth expansion gives the asymptotics of that tail.

## Verification

The library proves the zero theorem from **any probability mixture of the displayed polynomials**, allowing zero weights. Its conclusion uses the complex Fourier integral on the real unit interval. The Lean indices for the polynomials and the positive frequencies both start at zero.

- [Green](../../formal/BooleanMixing/Green.lean), [Arch](../../formal/BooleanMixing/Arch.lean) and [Curvature](../../formal/BooleanMixing/Curvature.lean) derive the positive cosine expansion of each polynomial using a symmetric tent kernel and the second Bernoulli polynomial.
- [Waves](../../formal/BooleanMixing/Waves.lean), [Nodes](../../formal/BooleanMixing/Nodes.lean) and [Integration](../../formal/BooleanMixing/Integration.lean) integrate the expansion, including the removable values at the lattice frequencies.
- [Spectrum](../../formal/BooleanMixing/Spectrum.lean), [Derivative](../../formal/BooleanMixing/Derivative.lean), [Signs](../../formal/BooleanMixing/Signs.lean) and [Interlace](../../formal/BooleanMixing/Interlace.lean) prove the gap and derivative estimates for the infinite series with positive residues in the convention $1/(p-z)$.
- [Fourier](../../formal/BooleanMixing/Fourier.lean) proves the theorem for positive normalized cosine weights. [Mixture](../../formal/BooleanMixing/Mixture.lean) sums both indices and proves `BooleanMixing.mixture_zeros` from the polynomial mixture itself.

The product sign rule, the limiting mixture from the Boolean orbit, its strict weights, the sine product, the asymptotic analysis and the Legendre bounds are manuscript arguments. The numerical calculation uses integer intervals with outward rounding in Python 3. The first numerical command checks the tail from the four displayed intervals. The second runs a small example. The last computes all the inputs and checks the final enclosure.

~~~sh
lake build BooleanMixing
lake env lean -t0 -DwarningAsError=true papers/boolean-mixing/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/boolean-mixing/Audit.lean
lake env leanchecker -v BooleanMixing
lake env leanchecker --fresh -v BooleanMixing
python3 tools/check_boolean_mixing.py --tail-only
python3 tools/check_boolean_mixing.py --limit 128 --digits 600
python3 tools/check_boolean_mixing.py --limit 3072 --digits 13600
~~~
