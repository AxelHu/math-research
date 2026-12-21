<!-- 341 probability -->
# Entropy increments and fractional entropy powers of discrete sums

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/EntropyIncrements.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let independent discrete variables of finite Shannon entropy take values in a torsion-free abelian group. Write $H_A$ for the entropy of the sum over $A$ and $H$ for the entropy of the full sum, using natural logarithms. If the nonnegative weights satisfy $\sum_{A\ni i}\lambda_A\le1$ for every coordinate $i$, then

$$
\sum_A\lambda_A(e^{H_A}-1)^2\le(e^H-1)^2.
$$

For $H>0$, equality holds precisely when the blocks with $\lambda_A H_A>0$ have total weight one and each contains every nonconstant input. For sums $S_n$ of independent copies of a nonconstant variable, $(e^{H(S_n)}-1)/\sqrt n$ is strictly increasing from $n=1$ onwards.

## Verification

The Lean library has 64 proof modules and one root. The audit checks all 923 declarations, including 698 theorem constants. The statements below use the namespace `EntropyIncrements.Gauss`.

- [ProductPower](../../formal/EntropyIncrements/ProductPower.lean) proves `fractional_power`, `fractional_power_eq_iff` and `fractional_unshifted` for countable supports. The variant `finite_fractional_power` uses only finite sums in the statement.
- [IIDPower](../../formal/EntropyIncrements/IIDPower.lean) proves `iid_increment` and `iid_power_strictMono`. Every convolution order uses the same law. The deletion step includes the proof that removing any one coordinate gives the preceding sum law.
- [Coordinate](../../formal/EntropyIncrements/Coordinate.lean) defines `subsetEntropy`. Each coordinate has an alphabet with positive masses summing to one and finite label entropy. Independent sampling uses their product. The maps into the group may identify labels. Each sum is charged the negative logarithm of its full fibre mass. Taking the actual supports as the alphabets gives the usual model of the theorem.

## How the proof fits together

[GaussData](../../formal/EntropyIncrements/GaussData.lean) constructs the scalar comparison data for finite product laws. The proof includes the Gaussian integral identities, the second-order contraction of correlated Gaussian observations and the projection variance bound for overlapping blocks.

[Countable.Data](../../formal/EntropyIncrements/Countable/Data.lean) uses one real embedding for all signal values. A common sequence of finite boxes gives uniform convergence of the information curves. A uniform bound on the second derivative of the Fisher curve yields a continuously differentiable limiting score norm. The noise variance budgets pass to the limit by compactness at each time.

[ExactPower](../../formal/EntropyIncrements/ExactPower.lean) gives the scalar inequality and the strict case. The formal interval argument compares primitives using a moving minimum. The paper gives a level-set proof of the same estimate.

The paper also proves a theorem for several separate convolution decompositions satisfying a conditional variance inequality. The realization of the scalar data in this library covers independent product inputs. The general decomposition theorem, linear programming duality, the finite-variance asymptotic and the maximal correlation application are paper proofs.

## Reproduction

From the repository root with the pinned Lean 4.29.0 toolchain, run

~~~sh
lake build EntropyIncrements
lake env lean -t0 -DwarningAsError=true papers/entropy-increments/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/entropy-increments/Audit.lean
lake env leanchecker -v EntropyIncrements
lake env leanchecker -v --fresh EntropyIncrements
~~~

Run pdfLaTeX three times in the paper directory to resolve cross-references.

For a byte-for-byte rebuild of the PDF use `SOURCE_DATE_EPOCH=1797893820` and `TZ=UTC` with the same TeX installation.
