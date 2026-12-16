<!-- 134 additive -->
# Transferring infinite Sidon sets into the primes and other large sets

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean library](../../formal/SidonTransfer.lean) · [Audit](Audit.lean)

Theorem 1.1 moves pieces of a single infinite Sidon set into any infinite target set. The lower bound uses the best source relative density at *any later scale*. In particular a target containing $x^{1-o(1)}$ positive integers up to $x$, including the primes, supports exactly the same attainable lower counting exponents as the positive integers. This includes attainment by one set, and improves the $2/5$ lower bound in [MathOverflow question 518055](https://mathoverflow.net/questions/518055/on-sidon-sets-of-primes) to $\sqrt2-1$ by transfer from Ruzsa. It does **not** prove that $1/2$ is attained or settle [Erdős problem 39](https://www.erdosproblems.com/39).

Section 3 gives a different transfer into the primes by one rounded dilation. Only that section uses the classical Riemann hypothesis (see [the OpenAI preprint](https://github.com/openai/math/tree/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026)). It includes an arbitrary-label mean square estimate and a metric asymptotic.

## Verification

**Selected results, not an end-to-end proof.** Lean verifies the shell-alignment and Sidon-preservation argument on an arbitrary index type, the finite translation pigeonhole step and preservation by rounding at every dilation factor at least two. It does not formalize construction of all the pieces, the Fourier and prime estimates, or the counting asymptotics.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build SidonTransfer
lake env leanchecker --fresh SidonTransfer
lake env lean -t0 -DwarningAsError=true papers/sidon-transfer/Audit.lean
~~~
