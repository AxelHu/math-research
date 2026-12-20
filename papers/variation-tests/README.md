<!-- 244 probability -->
# Sharp transport and entropy bounds for two circle multipliers

AxelHu, with Codex · Preprint 244 · [Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/VariationTests.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Examples](../../tools/check_variation_tests.py)

Let μ be a probability on the circle invariant under multiplication by two multiplicatively independent integers P,Q ≥ 2. They can have prime factors in common. Write Hᵣ for the entropy in nats of the r equal half-open cells, Dᵣ = log r − Hᵣ, ν for the image of μ under multiplication by k and L = log(r/k), with 1 ≤ k ≤ r.

## Results

* **Theorem 1 and Corollary 2.** If g is nonnegative of Haar integral one and has pointwise κ-variation at most V, then Hᵣ ≤ log k + ν(g)L + O(1). The constant may depend on P,Q,V and the fixed finite κ ≥ 1. For an arc of length bounded below take its normalized indicator. Over all arcs, the absolute discrepancy of ν times L is at most Dᵣ + O(1). The estimates allow jumps, isolated changes of value and arbitrary choices of endpoints.
* **Theorems 3 and 4.** One coupling with Haar probability controls all convex functions of the signed displacement. In particular Wₚ(ν,Haar) L ≤ cₚ(Dᵣ + C) in the shortest arc metric, where cₚ = 1/(2(p+1)^(1/p)) and c∞ = 1/2. The constant C depends only on P,Q. A mixture of Haar and a mass at zero realizes all the leading constants. When Dᵣ tends to infinity with 0 < s = Dᵣ/L ≤ 1, asymptotic equality even at a varying exponent forces approximation in W₁ up to o(s) by the mixture with mass s on a common fixed point. Near equality then holds uniformly in the exponent. Proposition 18 gives approximation by an invariant mixture along a subsequence without assuming near equality. The entire family of normalized distances to Haar converges uniformly over all exponents to the corresponding distances of one invariant law.
* **Theorem 5.** At small relative entropy deficit a single invariant singular measure controls first-order deviations for moving tests of bounded κ-variation. It gives lower and upper limits at jumps. This extends the [earlier tangent result](../entropy-tangents/paper.pdf).

The proof starts with branch estimates for varying tests. The common zero set along the semigroup reduces to a finite collection of rational points. A finite projection allows one to apply the two endpoint arguments and the information estimates of [Preprint 236](../bounded-remainder/paper.pdf). The issue of singular nonatomic invariant measures for multiplication by two and three remains open.

## Verification in Lean

The library proves the finite weighted estimate in Section 3. Its exact inputs and constants are given in Section 10. The two entry statements use an arbitrary finite sample, a digit map, a nonnegative weight on each sample point and a real inner product space. The mass need not be normalized. Repeated words and zero weights are allowed.

| Modules | Results |
|---|---|
| [Fiber](../../formal/VariationTests/Fiber.lean), [Price](../../formal/VariationTests/Price.lean), [Drift](../../formal/VariationTests/Drift.lean) | Conditional digit distributions, disintegration, telescoping conditional relative entropies and a square-root estimate for the conditional drift. |
| [Center](../../formal/VariationTests/Center.lean), [Innovation](../../formal/VariationTests/Innovation.lean) | Orthogonality of centered differences using the actual suffixes, and the cost on the diagonal. |
| [Blocks](../../formal/VariationTests/Blocks.lean), [Bias](../../formal/VariationTests/Bias.lean), [Moment](../../formal/VariationTests/Moment.lean) | Summing a symmetric kernel on each block, recombining the blocks and bounding the second moment with the word deficit. |
| [Words](../../formal/VariationTests/Words.lean), [Geometric](../../formal/VariationTests/Geometric.lean) | Word cells from digits, the geometric row bound and `short_window` for uniformly centered vectors with decay inside each time window. |
| [Strip](../../formal/VariationTests/Strip.lean), [Envelope](../../formal/VariationTests/Envelope.lean), [Diagonal](../../formal/VariationTests/Diagonal.lean), [Decay](../../formal/VariationTests/Decay.lean) | Uniform centering, change from location to digit time, telescope along each sampled word and the Gram bound for sums over delays. |
| [Transfer](../../formal/VariationTests/Transfer.lean) | `finite_branch_moment` from the branch norm and inner product bounds, evaluation and one-digit averaging identities. Includes the contribution of the terminal delay. |

These are 15 submodules and one library entry. The analytic estimates on the original functions, the limits, the entropy inputs from earlier papers, the coupling and the full theorems are proved on paper.

## Reproduction

Use the toolchain pinned in this repository. From the root run

~~~sh
lake build VariationTests
lake env lean -j1 -t0 -DwarningAsError=true papers/variation-tests/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/variation-tests/Audit.lean
lake env leanchecker -v VariationTests
lake env leanchecker --fresh -v VariationTests
python3 -B tools/check_variation_tests.py
~~~

The standalone Python program uses the standard library. It checks the arithmetic adjustment, uniform digit averaging for a discontinuous test, the time rearrangement and the conditional entropy identity. The quantile comparison uses exact rational moments and positive-part functions on 70 mixtures. These computations illustrate the proof and do not estimate the unknown uniform remainder.
