<!-- 343 probability -->
# Second-order bounds for fractional entropy powers and all convolution orders

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/EntropySecondOrder.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let independent discrete random variables with finite Shannon entropy take values in a torsion-free abelian group. Write $H_A$ for the entropy of the sum over $A$ and $H$ for the entropy of the full sum. All logarithms are natural. Suppose $\lambda_A\ge 0$ and $\sum_{A\ni i}\lambda_A\le 1$ for every input. For $\Lambda=\sum_A\lambda_A\ge 1$ we prove

$$
\sum_A\lambda_A e^{2H_A}\le e^{2H}+64(\Lambda-1).
$$

There is strict inequality when $\Lambda>1$. For independent copies let $H_n$ denote the entropy at order $n$. The sequence $(e^{2H_n}-64)/n$ is strictly increasing from $n=1$, and

$$
H_{n+1}-H_n>\tfrac12\log(1+1/n)(1-64e^{-2H_n}).
$$

Thus $H_1\ge\log 8+\tfrac12\log(1/\epsilon)$ suffices for relative error $\epsilon$ at all orders when $0<\epsilon<1$.

## The sharper inequality

For $c\ge 63$ set $\Phi_c(z)=(z-1)^2-(z-c)_+^2/c$. Consider independent pairs $(Z_j,R_j)$ whose sums all have the law of $Y$. The pairs may be on unrelated probability spaces. Assume nonnegative weights and

$$
\sum_j w_j\,\operatorname{Var}\big(\mathbb E[g(Z_j+R_j)\mid Z_j]\big)
\le \operatorname{Var}(g(Y))
$$

for every bounded real test $g$. Then $\sum_j w_j\Phi_c(e^{H(Z_j)})\le\Phi_c(e^{H(Y)})$. When $c>63$ and $H(Y)>0$, equality holds exactly when the indices with $w_j H(Z_j)>0$ have total weight one and each corresponding $R_j$ is constant. The correction term in Corollary 1.4 uses $T=\min(e^{H(Y)},c)$. The equality characterization is only asserted for $c>63$.

## Verification

The Lean 4.29.0 library has 92 proof modules and a root. It builds on [Entropy increments and fractional entropy powers of discrete sums](../entropy-increments/README.md). The audit checks every local declaration and traces its transitive axioms. Names below are in `EntropySecondOrder`.

| Paper | Entry points |
| --- | --- |
| Theorem 1.1 | [FractionalPower](../../formal/EntropySecondOrder/FractionalPower.lean) proves `fractional_second_order` and `fractional_second_order_strict`. |
| Corollary 1.2 | [AllOrders](../../formal/EntropySecondOrder/AllOrders.lean) proves `iid_power_strictMono`, `iid_increment` and `iid_uniform`. |
| Theorem 1.3 | [Convolution](../../formal/EntropySecondOrder/Convolution.lean) proves `convolution_splice` and `convolution_splice_eq_iff` directly from the conditional variance hypothesis. [Equality](../../formal/EntropySecondOrder/Equality.lean) also gives `fractional_splice_eq_iff`. |
| Corollary 1.4 | `convolution_corrected` and `convolution_corrected_strict` cover general pairs. `fractional_corrected` and `fractional_corrected_strict` cover partial sums. |
| End of Section 4 | [Variants](../../formal/EntropySecondOrder/Variants.lean) proves the two alternative powers together in `variance_alternatives`. |
| Section 5 | [SharpOrder](../../formal/EntropySecondOrder/SharpOrder.lean) proves `Example.deletion_example` with all product hypotheses and packing constraints. [Deletions](../../formal/EntropySecondOrder/Deletions.lean) gives the uniform tail in `Example.lower_tail`. |

Use the actual supports as labels, their positive probabilities as weights, and the inclusions as signal maps. The code also allows repeated signal values if the **label** laws have finite entropy. The summability hypothesis is on the labels. No moment bound is used in the upper inequalities. In a general pair `true` indexes the retained summand and `false` the remainder. One index specifies the common sum law. For an empty family the left side is zero.

## Proof route

* [PosteriorTest](../../formal/EntropySecondOrder/PosteriorTest.lean) identifies the conditional Hermite coefficients of the finite observation channel. The signed first mode matches the score convention of the previous library. [Secant](../../formal/EntropySecondOrder/Secant.lean) obtains the matrix derivative inequality by differentiating a finite-step comparison at zero. [Lowering](../../formal/EntropySecondOrder/Lowering.lean) uses all the noise splittings.
* [Backward](../../formal/EntropySecondOrder/Backward.lean) implements the local affine argument in Section 3.2. [MatrixPower](../../formal/EntropySecondOrder/MatrixPower.lean) integrates the two differential bounds for the same cost.
* [FiniteTest](../../formal/EntropySecondOrder/FiniteTest.lean) removes the degree cutoff against the required tests. [BlockEstimate](../../formal/EntropySecondOrder/BlockEstimate.lean) uses an actual average of the full score over omitted coordinates. [EstimateLimit](../../formal/EntropySecondOrder/EstimateLimit.lean) controls countable truncations by convergence of each majorant's integral. This allows different truncations for different decompositions. The product theorem also has a direct proof by taking common finite rectangles for the partial sums.
* [ChangeLaw](../../formal/EntropySecondOrder/ChangeLaw.lean) and [EntropyLoss](../../formal/EntropySecondOrder/EntropyLoss.lean) prove the deletion cost by transferring the deleted perturbation into the Gaussian label and normalizing a change of measure. [LatticeScale](../../formal/EntropySecondOrder/LatticeScale.lean) uses a wider Gaussian to bound the entropy from above. These arguments establish the lower bound without formalizing a separate data-processing theorem or a two-sided Riemann-sum asymptotic.

The lower example has one lattice Gaussian and $n$ independent three-point perturbations. A single width works for every $n\ge 1$ above any prescribed total entropy threshold. It gives a deficit larger than $\Lambda-1$ and leaves the optimal constant and the best rate for identically distributed inputs open.

## Reproduction

From the repository root, run

~~~sh
lake build EntropySecondOrder
lake env lean -t0 -DwarningAsError=true papers/entropy-second-order/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/entropy-second-order/Audit.lean
lake env leanchecker -v EntropySecondOrder
lake env leanchecker -v --fresh EntropySecondOrder
~~~

In the paper directory, run pdfLaTeX three times. For a byte-for-byte rebuild with the same TeX installation, use `SOURCE_DATE_EPOCH=1797897600` and `TZ=UTC`.
