<!-- 328 probability -->
# Exact Hausdorff measures for random subsets coded by labelled trees

AxelHu, with Codex · Preprint 328 · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/LabelledTrees.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Finite checks](checks/verify.py)

An $M$-ary tree has independent edge labels from $N$ contracting similarities with probabilities $p_i>0$. Assume the open set condition and write $m_i=M p_i$. The paper distinguishes positive critical measure, relative interior and coverage of the entire deterministic attractor. These give different thresholds. At uniform criticality $M=N$ the exact Euclidean gauge is $t^s\log(1/t)\log\log\log(1/t)$. For equal contraction ratio $r$ its value on the random image is $2M\log(1/r)/(M-1)$ times the ordinary $s$-dimensional Hausdorff measure of the attractor. Theorem 1.2 also gives the measure identity for unequal contraction ratios.

Theorem 1.3 handles negative logarithmic drift under the biased letter law. With a supercritical letter, a power-moment equation gives the exponent in the zero–infinity series test. Divergence can be arbitrarily slow. The paper answers Conjecture 5.5 and the questions in Remarks 5.4, 5.6 and 5.7 for the settings specified in [Allaart and Jones, Section 5](https://doi.org/10.4171/JFG/159) and uses the dimension formula of [Allaart and Streck](https://arxiv.org/abs/2506.22959v2). The proof uses no other library from this series.

## Formal coverage

The Mathlib library is `LabelledTrees`. Its contribution to Section 5 is unconditional for the explicit finite binomial chain, including a stronger range of scales. For $M\ge2$ set $a=(M-1)/(2M)$ and start with $Z_0=1$. Given $Z_n=z$, the next population is distributed as $1+\operatorname{Bin}(Mz-1,1/M)$. If $K_n\to\infty$ and $K_n^2/n\to0$, then for each $c>0$,

$$
 \frac{\log\mathbb P(Z_n>canK_n)}{K_n}\longrightarrow -c .
$$

In particular the lower bound for $K_n=\log\log n$ holds with any two strictly separated positive thresholds. The finite expectation named `others` tests $Z_n-1$. All displays involving the total population add the distinguished path back.

| Modules | Verified result |
| --- | --- |
| Generating, Flow, Iterates | Compare the iterated binomial generating function and its derivative with two explicit linear fractional flows. |
| Counts, Population | Normalization, size bias and the two finite generating functions, starting from binomial sums. |
| Pole, CriticalTilt | Matching asymptotics for the two barriers, including the exponentially shifted argument at distance $\theta/K_n$ from the pole. |
| Moments, TiltedMoments, Window, Moderate | Identify polynomial moments by integration over the unit square. Localize to an arbitrary open interval using a polynomial and undo the tilt. Combine the resulting lower estimate with exponential Markov for the stated logarithmic limit. |
| Thresholds, FinitePlan | Construct one finite threshold list for every positive error and prove its cost bound for every process satisfying the stated hazard inequality. |
| NullCover, LightCells | Deduce zero and infinite metric Hausdorff measure almost surely from finite covering and bad-mass hypotheses. The statements allow different spaces for original and biased laws and different depths for the pieces meeting one set. |

The geometric applications in Section 8 use `Transfer` on the divergence side, and `CellCover`, positivity and an expected bad-mass bound on the convergence side. These are explicit hypotheses. The metric measure is Mathlib's `Measure.mkMetric`. Construction of the random fractal, the crossing and perpetuity estimates, the pathwise iterated-logarithm law, the Euclidean normalization and the remaining geometric applications are proved on paper.

## Verification

Run `lake build LabelledTrees` and check both `Statement.lean` and `Audit.lean` with `lake env lean -j1 -DwarningAsError=true`. Replay with `lake env leanchecker -v LabelledTrees`. The audit checks every declaration, including private helpers, and reports the compiler-generated recursion auxiliaries separately.

Run `python3 papers/labelled-trees/checks/verify.py` with the standard library. It uses exact rational arithmetic for 117 varying target words, 48 finite tilt comparisons and a 1,673-trial adaptive budget. Other tests cover the first-generation obstruction and a mixed-label parameter choice. They provide finite checks only. Three passes of pdfLaTeX build the paper.
