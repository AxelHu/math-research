<!-- 316 probability -->
# Survival below moving barriers and a random phase for branching random walk

AxelHu, with Codex · Preprint 316 · [Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/BarrierPhase.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Exact finite tests](checks/verify.py)

## A positive phase density

[Supplement](density.pdf) · [Supplement source](density.tex)

Assume the law of the entire finite family has finite support and every displacement lies in a common $h\mathbb Z$. The barrier can still have the roughness and upward spikes permitted below. The positive part of the phase law has a strictly positive, locally Hölder continuous density $A$, including a right limit at zero. Extinction may leave an atom at zero.

At generation $n$ count the living vertices whose descendant subtree has phase above $z$, using the original clock and absolute positions. Let $M_n(z)$ be the probability of counting exactly one. Then $L_z(n)M_n(z)$ converges to $A(z)$ at a power rate uniformly on each compact interval $[0,Z]$. The conditional density on survival is $A(z)/\mathbb P(S)$.

## Survival and population counts

For a branching random walk in boundary normalization assume a finite mean family size and a third moment of the sum of the absolute displacement and log family size under the weighted law. The wall can be a bounded perturbation of an absolutely continuous reference $F$ with $F'(t)=O(t^{-2/3})$ on a late half-line. Upward spikes of arbitrary height are allowed between observations with bounded gaps.

- **Theorem 1.1** gives positive probability of infinite survival exactly when $W'=F'-C/W^2$ has an eventually positive global solution, where $C$ is half the weighted variance times the square of $\pi$. The least solution gives the one-particle survival cost.
- **Theorem 1.2** gives a random initial value selecting a different solution that determines the minimum and logarithmic counts to within $O(\log n)$. The conditional law of the initial excess has no atoms and full support on the positive half-line. At the critical cube-root barrier the first random correction to the minimum has order $n^{1/3}/(\log n)^2$.
- **Section 8** gives the same accuracy for all sufficiently wide local windows below the reference ceiling, with exceptional probability smaller than any specified inverse power after choosing the error constant. The phase can be recovered along every unbounded subsequence of generations, including one chosen from the tree. Theorem 8.2 proves that equal adjacent intervals have comparable phase probabilities on every bounded range, including intervals starting at zero after omitting extinction. It gives relative upper and lower power bounds for nested intervals.
- **Section 9** gives a common random amplitude for fluctuations of the minimum and log population, and a characterization of all possible deterministic scales $L$. With bounded positive logarithmic growth rate $a(\log t)=tL'(t)/L(t)$ bounded away from zero and Lipschitz in logarithmic time, the exact test is $\int^\infty L(t)t^{-4/3}dt<\infty$. The amplitude is an analytic, strictly concave function of the phase with positive Schwarzian derivative. Proposition 9.3 relates upper quantiles to the separation from the least solution. Power scales and logarithmically corrected cube-root scales give different upper tails. On survival the positive part of the amplitude has all moments, while the negative part has both finite and infinite positive moments. Proposition 9.5 gives absolute continuity under additional log-concavity conditions on the family law.
- **Section 10** uses [Preprint 315](../barrier-fronts/paper.pdf) to identify the two periodic fronts. Every fixed admissible parameter gives the positive branch almost surely on survival. Only this section uses that paper.

The Lean library is independent of the other manuscripts.

## Verification scope

The Lean library proves **Corollary 3.2 for every finite joint law of finite families**. There can be no children, and sibling displacements may have arbitrary dependence. The support of the law of a whole family must be finite. The formalization does not impose a binary, non-lattice or sibling-independence hypothesis.

A family is a finite probability table with rows indexed by Ω and slots indexed by ι. The indicators a(u,i) encode which slots exist, and d(u,i) gives their displacements. Unused slots do not contribute to the moment sums or to any legal path. The data in `BarrierPhase.Family` require the following identities and strict inequality, with all sums over row-slot pairs.

```text
sum p(u) a(u,i) exp(-d(u,i))           = 1
sum p(u) a(u,i) exp(-d(u,i)) d(u,i)    = 0
sum p(u) a(u,i) exp(-d(u,i)) d(u,i)^2  = σ² > 0
```

Write C = π²σ²/2. The measure on trees is the independent product of this family law over all finite words. The event in `Family.alive δ` is existence of a single infinite ray using active slots whose first n displacements sum to at most nδ for every n. The finite label space has measurable singletons.

* `Family.linear_barrier` gives positive k, K and η such that for all 0 < δ < η, the probability of that event lies between k exp(−√(C/δ)) and K exp(−√(C/δ)).
* `Family.linear_log_error` gives positive A and η such that for all 0 < δ < η the probability is positive and its logarithm plus √(C/δ) has absolute value at most A.
* `Twins.actual` proves this for a law giving two children displaced together by −log 2 with probability 1/8, two displaced together by log 2 with probability 1/2, and no children with probability 3/8. The tilted variance is (log 2)².

[Statement.lean](Statement.lean) restates the event, the exact identity with the infimum of the finite-generation probabilities, the two inequalities, the logarithmic estimate with its expanded variance, and the example. [Audit.lean](Audit.lean) checks the dependency closure of all declarations in the imported project modules.

## Proof organization

| Modules | Content |
| --- | --- |
| Law, Taylor, Moments, Harmonic, Wave, Width | Centered tilted law, uniform trigonometric estimates and a signed margin for the sine plus a multiple of its square at two nearby widths. |
| Geometry, Clipping, Gain | Endpoint signs, an explicit exponential correction for bounded jumps, and the strict gain paying for the loss from multiple successful children. |
| Success, Family, Recursion | Deterministic product inequalities, change of measure and the exact nonlinear recursion for a family, including empty rows. |
| Lower, LowerConstant, Contraction, UpperProfile, Upper, Asymptotic | Two comparison functions, a strictly contracting bound away from the lower endpoint, a negative step at the initial wall, and width-independent constants. |
| TreeLaw, Arrival, InfinitePath, LinearBarrier | Product measure on the labelled tree, independent root and child subtrees, finite branching, measurability and continuity of probability along the decreasing survival events. |
| Twins | The correlated finite example above. |
| Selection | For any finite list, bounds on the difference between two success probabilities by the two sums over a selected child. The square-root weighting used to control the logarithm of the sibling failure probabilities also gives a subprobability. |
| WidthFlow, Sensitivity, ThreeWidths | The reciprocal equation for two widths, the exact derivative ratio for three widths and the integrated bounds on the logarithm of the sensitivity ratio given the limiting relative separation. |
| DensityLimit | Uniform convergence with explicit power error and positive lower bound from the dyadic log estimate in Section 6 of the supplement. |
| DensityIdentification | Identification at a Lebesgue point from the two mass inequalities and limiting data in Section 8 of the supplement. |

The two density files verify these limit arguments. Estimates for the branching process and killed walk, the threshold comparisons and the deduction of absolute continuity remain in the paper.

The linear-wall formalization uses bounded jumps and a bounded number of slots. The additional statements `Valid.interval`, `Valid.sqrt_cost`, `WidthFlow.reciprocal` and `WidthFlow.three_widths` isolate deterministic parts of Sections 8 and 9. The general marked third-moment case, Theorems 1.1–1.2, the random term in Corollary 1.3, the doubling theorem, fluctuation laws and periodic selection still require paper proofs.

## Reproduction

Use Lean 4.29.0 with Mathlib and its dependencies on `LEAN_PATH`. From the directory containing `formal/` and `papers/`, run the following commands. A Mathlib checkout can supply the environment through `lake env`. The shell script copies the sources to a new temporary directory, builds with one thread and warnings as errors, checks both independent files and runs `leanchecker` on the root. It prints the path containing its logs.

```sh
bash papers/barrier-phase/checks/recheck.sh
python3 -I -B -O papers/barrier-phase/checks/verify.py
```

Run pdfLaTeX three times each on `paper.tex` and `density.tex` in the paper directory.

The standard-library Python check exhausts all labels of complete binary trees through height three and compares the event probabilities to a separate exact recursion for six slopes. It checks the correlated example, including equality at the wall. The finite-law linear asymptotics are proved in Lean.
