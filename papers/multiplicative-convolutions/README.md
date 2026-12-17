<!-- 162 geometry -->
# Absolute continuity of arithmetic products of self-similar measures

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/MultiplicativeConvolutions.lean) · [Audit](Audit.lean)

Let $X_1,\ldots,X_k$ be independent random variables with real
self-similar laws, none identically zero. The preprint proves

$$
\sum_i \dim_{\mathrm H} \mu_i > 1
\quad\Longrightarrow\quad
\operatorname{Law}(X_1\cdots X_k)\ll\mathcal L^1,
\qquad \mu_i=\operatorname{Law}(X_i).
$$

Consequently, for real self-similar sets other than $\{0\}$ the same
dimension threshold gives positive length of the arithmetic product.
These are the two questions in [Banaji and Yu, Conjectures 4.5–4.6](https://doi.org/10.1007/s42543-026-00134-5);
the measure result here uses Hausdorff rather than correlation dimensions.
Neither separation nor any arithmetic hypothesis is imposed. Positive
length here does not assert nonempty interior.

Theorem 1.2 applies to real analytic maps into $\mathbb R^r$ under
a rank test on every subspace. Examples include distance and radial
projection from every fixed center. Section 7 gives a weaker, weighted
test and sharp strict inequalities for simultaneous positive monomials.
The proof uses independent renewal clocks, the exchange method and
local Fourier estimates; see also [Orbit images](../orbit-images/).

## Verification

**Selected parts only.** Lean verifies the finite renewal balance,
bounded-list cost with adaptive states, shifted grids and involution
steps, common-subspace finite decoding, the sparse coin and
nearest-integer counting arguments, the absolute continuity implication
from summable bands, and the rank accounting for weighted cuts.
The entropy and Fourier estimates and the application to the two
conjectures are manuscript proofs, not end-to-end Lean theorems.

From the repository root:

```sh
lake build MultiplicativeConvolutions
lake env leanchecker --fresh MultiplicativeConvolutions
lake env lean -t0 -DwarningAsError=true papers/multiplicative-convolutions/Audit.lean
```
