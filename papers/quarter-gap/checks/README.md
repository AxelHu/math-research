# Checks for the quarter bound

Use Python 3.11 or newer with the standard library and assertions enabled.

```sh
python3 profiles.py
python3 window.py
```

## Envelopes, limiting maps and finite word lengths

**profiles.py** tests 585 pairs of rational parameters, comparing with
41 low-contact choices for each pair. It checks the two intersections,
the exact maximizing order and the strict quarter ceiling in rational
arithmetic.

The check for Proposition 7.1 uses the three rational maps in its proof,
with $\rho_0=127/128$ and $M=2^{17}$. It proves by rational inequalities
that the stationary entropy ratio is at most $1/64$, while the first
eight finite optimizations all equal one. For the denominator of the
geometric series it uses
$1-\rho_0^{1/64}\ge(1-\rho_0)/64$.

The final table evaluates upper and lower estimates from Section 6 at
three entropy ceilings and three sizes, using the limiting parameter
$\lambda_0$ and $u=1$. The alphabet size $\lfloor A^r\rfloor$ comes
from exact integer root extraction. The displayed logarithms and
bounds use floating point. The estimates are for that parameter, and
do not perform the separate endpoint tuning of Section 6.2.

## The adaptive duration in one window

**window.py** uses a high observation that has mass one half at zero
and spreads the remaining half uniformly over the upper half of the
grid. Its information values are one bit and $k$ bits. The auxiliary
source chooses fair digits from $\{0,3\}$ in base four, with reference
odds $63:1$. The adaptive rule allocates $k-1$ units of time on the
atom and zero on the diffuse branch, rounding completed blocks down.
The comparison uses the auxiliary source for the whole window.

The image cells and their integer weights are computed exactly for
each sampled dilation. Entropies use floating point logarithms.
Two midpoint quadratures illustrate the average over $[1,2]$.
The target column is the leading term in Lemma 3.1, before its
sublinear error. These examples illustrate the scale choice. The
finite theorem with explicit error is proved in Appendix A and
in Lean.
