<!-- 134 additive -->
# Transferring infinite Sidon sets into the primes and other large sets

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean library](../../formal/SidonTransfer.lean) · [Audit](Audit.lean)

Theorem 1.1 moves pieces of a single infinite Sidon set into any infinite target set. The lower bound uses the best source relative density at *any later scale*. In particular a target containing $x^{1-o(1)}$ positive integers up to $x$, including the primes, supports exactly the same attainable lower counting exponents as the positive integers. This includes attainment by one set, and improves the $2/5$ lower bound in [MathOverflow question 518055](https://mathoverflow.net/questions/518055/on-sidon-sets-of-primes) to $\sqrt2-1$ by transfer from Ruzsa. It does **not** prove that $1/2$ is attained or settle [Erdős problem 39](https://www.erdosproblems.com/39).

Section 3 gives a different transfer into the primes by one rounded dilation. Only that section uses the classical Riemann hypothesis (see [the OpenAI preprint](https://github.com/openai/math/tree/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026)). It includes an arbitrary-label mean square estimate and a metric asymptotic.

## Verification

**Selected results, not an end-to-end proof.** Lean verifies the shell-alignment and Sidon-preservation argument on an arbitrary index type, the finite translation pigeonhole step and preservation by rounding at every dilation factor at least two. For arbitrary shell weights, Lean now also constructs the original separated winning shells, with gap ≥2, displacement ≤2, at most four preimages per winner, and one-quarter prefix coverage. Lean checks a two-parameter alternative to the random shell-selection step: choose **one** affine circle tag `u ↦ θu+φ` for all shells. Distinct integer labels have independent uniform tags. The exact variance yields a one-shell failure bound of `4(1−w)/(|U|w)` below half of the expected count. Borel–Cantelli gives one pair of parameters valid at every sufficiently large scale with `|U_j|w_j ≥ (j+1)²`. The added offset cancels from equal pair sums, so the original alignment lemma still applies. This replaces, rather than proves, the one-parameter Fourier lemma as stated. The running-quota construction is also verified: when the finite resource estimates hold, one can select nonreused source integers across every shell at once, translate each piece into its prescribed target, obtain exactly the cumulative quotas, and prove Sidon for the one combined family. The paper’s constants 1/2, 1/4, 3 and 1/32 imply the finite pigeonhole budget even at a rounding boundary. For the actual normalised logarithmic weights and every exponent parameter greater than one, the circle arcs, their separation, the occupancy cutoff, existence and monotonicity of later density maximisers, and the concrete shell selections are now checked. The pieces give a single Sidon subset of the original target, with all the cumulative integer quotas simultaneously. Still missing is the final comparison of those quotas with the stated counting profile and, separately, the RH prime estimate. In particular this is not a proof of a new Sidon exponent.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build SidonTransfer
lake env leanchecker --fresh SidonTransfer
lake env lean -t0 -DwarningAsError=true papers/sidon-transfer/AffineStatement.lean
lake env lean -t0 -DwarningAsError=true papers/sidon-transfer/Audit.lean
~~~
