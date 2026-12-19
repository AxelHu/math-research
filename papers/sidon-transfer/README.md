<!-- 134 additive -->
# Transferring infinite Sidon sets into the primes and other large sets

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean library](../../formal/SidonTransfer.lean) · [Exponent statements](SpectrumStatement.lean) · [Audit](Audit.lean)

Theorem 1.1 moves pieces of a single infinite Sidon set into any infinite target set. The lower bound uses the best source relative density at *any later scale*. In particular a target containing $x^{1-o(1)}$ positive integers up to $x$, including the primes, supports exactly the same attainable lower counting exponents as the positive integers. This includes attainment by one set, and improves the $2/5$ lower bound in [MathOverflow question 518055](https://mathoverflow.net/questions/518055/on-sidon-sets-of-primes) to $\sqrt2-1$ by transfer from Ruzsa. It does **not** prove that $1/2$ is attained or settle [Erdős problem 39](https://www.erdosproblems.com/39).

Section 3 gives a different transfer into the primes by one rounded dilation. Only that section uses the classical Riemann hypothesis (see [the OpenAI preprint](https://github.com/openai/math/tree/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026)). It includes an arbitrary-label mean square estimate and a metric asymptotic.

## Verification

**Theorem 1.1's quantitative transfer bound is formalized end to end.** [Independent statement](Statement.lean): its positive constant is chosen before the source and target; the output is one infinite Sidon subset of the given target. For all sufficiently large **real** thresholds the lower bound counts at `8x`, uses the supremum of source density over **all** later real scales, and retains the paper’s exact logarithmic factors. No RH or outside mathematical assumption is used.

The proof follows the separated-shell construction in Section 2: choose separated winners with at least one-quarter prefix coverage; allocate the actual logarithmic weights; translate disjoint finite source pieces into the target without reuse; pay discarded shells a bounded total; and absorb that constant using an infinite extension. Two local variations are explicit. The [affine circle argument](AffineStatement.lean) marks all integers by one common pair of parameters, `u ↦ θu+φ`. Distinct marks are pairwise independent, and the common offset cancels from equal pair sums. This replaces the one-parameter Fourier tent lemma rather than claiming to verify that lemma as stated. The continuation step uses a maximal Sidon extension and the original observation that a point greater than twice the old maximum can always be adjoined.

**Corollary 1.2's equality of the sets of attainable exponents is also formalized, including for the primes.** [Independent statements](SpectrumStatement.lean) use the actual liminf over real cutoffs. To lower an exponent, rank selection produces the exact cumulative count `⌊M^p⌋₊` for `0 < p ≤ 1`, or `Nat.log 2 (M+1)` for exponent zero, where `M` is the original count. For the primes, a central binomial coefficient gives the required `c x / log x` bound in place of the prime number theorem. Thus the same exponent `1/2` is attainable by an infinite Sidon set in the primes if and only if it is attainable in the positive integers; the elementary difference bound verifies that this is the upper endpoint. Neither assertion claims it **is** attainable.

**Corollary 1.3 (spacing of peaks)** is formalized in the same statement file. From the original lower bound at peaks of one source set and an eventual logarithmic step ratio bounded by `t+o(1)`, it gives an infinite Sidon subset of every nearly full target with lower exponent at least `β/(β+(1−β)t)`. The proof balances the counts supplied by the previous and next peaks at each intermediate real scale.

Ruzsa’s construction used for the numerical lower bound `√2−1` is not formalized here. Section 3 now has a separate **conditional analytic-to-metric reduction** in [MetricStatement.lean](MetricStatement.lean). It checks almost-sure convergence of the actual integer-part prime count to its logarithmic main term as a ratio, assuming the stated summable mean-square errors on arbitrarily fine grids. The Borel–Cantelli step and passage to all sizes use no independence. It also checks the rounded-prime Sidon set, the at-most-one extra cutoff label, and the elementary lower bound for the logarithmic normalizer. The rounded-dilation theorem as stated in the paper is **not** proved from RH: the smooth explicit formula, uniform Fourier estimate, arbitrary-label mean-square bound and smooth-to-sharp approximation remain to be connected.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build SidonTransfer
lake env leanchecker --fresh SidonTransfer
lake env lean -t0 -DwarningAsError=true papers/sidon-transfer/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/sidon-transfer/AffineStatement.lean
lake env lean -t0 -DwarningAsError=true papers/sidon-transfer/SpectrumStatement.lean
lake env lean -t0 -DwarningAsError=true papers/sidon-transfer/MetricStatement.lean
lake env lean -t0 -DwarningAsError=true papers/sidon-transfer/Audit.lean
~~~
