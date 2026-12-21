<!-- 311 probability -->
# Survival at the critical absorption barrier for branching random walk

AxelHu, with Codex · Preprint 311 · [Paper](paper.pdf) · [Source](paper.tex) · [Formal statements](Statement.lean) · [Audit](Audit.lean) · [Finite tests](checks/verify.py)

For a branching random walk let $Q$ be the displacement law weighted by $e^{-X}$ and let $D$ count the siblings including the chosen particle. Assume $Q$ is a probability, $E_Q X=0$, $0<\sigma^2=E_QX^2<\infty$ and the original offspring count has finite mean. Set $h_*=(3\pi^2\sigma^2)^{1/3}$ and $A=3h_*/2$.

The paper proves positive probability of survival below $A n^{1/3}$ under $E_Q(\log D)^{2+\eta}<\infty$ for some $\eta>0$. This answers the equality question after Theorem 1.2 of [Jaffuel (2012), p. 991](https://www.numdam.org/item/10.1214/11-AIHP453.pdf#page=3) and proves [Shi’s Conjecture 6.5](https://igor-kortchemski.perso.math.cnrs.fr/MAP575/docs/brw.pdf#page=116) under the stated assumptions. Section 1 explains the relation with Jaffuel’s later sketch in Section 6.1. For the lower barrier $A n^{1/3}(1-b/(\log n)^2)$, prescribed for all sufficiently large generations, with any nonnegative earlier values, the same conclusion holds when $b\le 1$. A moment above two for $X$ under $Q$ gives extinction for $b>1$. The paper treats every fixed depth of logarithmic corrections, and gives a bounded-offspring example showing the importance of the weighted tail.

Here $\sigma^2$ means the second moment under the weighted law from [Jaffuel, Section 2.1 and Lemma 2.2](https://www.numdam.org/article/AIHPB_2012__48_4_989_0.pdf#page=4). This agrees with $\Phi''(1)$ for the stated Laplace transform. The expanded formula on p. 990 appears to omit the minus sign in the exponential.

At equality, on a single event of positive probability, the total population at generation $n$ has logarithm $h_* n^{1/3}(1+2/\log n+o(1/\log n))$. Theorem 1.3 gives the corresponding profile uniformly over spatial cutoffs. Only the upper count estimates and lower bound on the minimum are asserted almost surely.

## Formal coverage

The Lean library is [CriticalAbsorption](../../formal/CriticalAbsorption.lean). The imports outside the library are all from Mathlib.

| Modules | Verified result |
| --- | --- |
| Remainder, Wave, TiltCost | Pointwise bounds with a positive fourth-order remainder, the comparison for a killed step and the cost of exponential tilting with marks. |
| Step, Tilt, Tail, FiniteSpectrum, Scale | Existence and control of a tilt by continuity and a sign change, absorption of the tail error under a second moment, then a logarithmic lower bound for a subeigenvalue. |
| Corridor, Confinement, Cutoff | A killed path recursion on the actual finite product probability space and the lower bound from every middle-half starting position, including a hard cutoff on an arbitrary nonnegative mark with the stated moment. |
| Hierarchy, Riccati | The exact derivative identities for all finite depths, the near-optimal width identity and impossibility of a global differentiable solution to the supercritical Riccati inequality. |
| Reserve, Budget | A deterministic lower bound on the margin at the last coefficient one, followed by summability after the moving-corridor and mark penalties. The argument also covers the wall with no logarithmic correction. |
| Families, Generation, Survival | A family cap, a conditional second moment estimate from pairwise independence between parents, its iteration using a law-preserving refresh map, and a quantitative bound for the intersection of decreasing alive events. |

More explicitly, rescale positions to $[0,\pi]$ by $k=\pi/W$. For a retention factor $g\in[0,1]$, let $L=E(1-g)$ and $R_k=E[X^2\min(k^2X^2,1)]$. For all sufficiently small $k>0$, all $L\le k^2\sigma^2/10^6$, and any horizon $n$, the marked survival mass from the middle half is at least

$$
 \tfrac12\exp\!\left(-2+n\left[-k^2\sigma^2/2+k^2 R_k/256-641L-C k^4\right]\right).
$$

The marks can depend on the step. The formal tilt is in angle coordinates, so the physical tilt is multiplied by $k$. For `Hierarchy` the functions clock, speed, drift and potential mean the iterated logarithm, $d_r$, $P_r$ and $S_r$. In the budget theorem the input $I$ is the cost integral divided by $h_*$, written in the variable $x=\log t$. The only input on $I$ is its derivative on a sufficiently late half-line.

The last formal result assumes a measurable generation weight with a representation as a sum of independent family totals conditionally on the history. A cap $a_n$ is for the transition from $n$ to $n+1$. Under the stated input conditions it proves

$$
  \mathbb P\left(\bigcap_n A_n\right)\ \ge\ (1+\textstyle\sum_n a_n)^{-1}
$$

and positive probability under the explicit budget bound. The construction of the marked path law on trees and verification of that bound for this process are paper arguments. The steering lemma, estimates for moving intervals, reduction from the width equation to the Riccati inequality, first crossings, profile transfer and heavy-tail example are also proved on paper. The formal statements make the division of responsibilities explicit.

## Verification

After registering the library, run `lake build CriticalAbsorption` and check both `Statement.lean` and `Audit.lean` with `lake env lean -j1 -DwarningAsError=true`. Replay with `lake env leanchecker -v CriticalAbsorption`. The audit checks every library declaration, including private helpers, and identifies compiler-generated recursion auxiliaries separately.

Run `python3 papers/critical-absorption/checks/verify.py` using the standard library. It checks a perfectly correlated sibling law, a nonsymmetric killed walk, 300 exact rational derivative calculations and the heavy-tail integral bounds. These are finite tests. Three passes of pdfLaTeX build the paper.
