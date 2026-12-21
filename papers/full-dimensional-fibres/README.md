<!-- 329 geometry -->
# Full-dimensional fibres on compact metric spaces

AxelHu, with Codex · Preprint 329 · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/FullFibres.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

The paper answers [Balka, Darji and Elekes, Problems 9.3–9.5](https://arxiv.org/pdf/1408.2176v2#page=41). For each atomless probability on a compact metric space, prevalent continuous maps have smooth occupation densities. Every value of positive density carries a conditional probability preserving the two lower measure dimensions. A separate characterization determines when a prevalent map has a fibre of full set dimension. Section 5 constructs a compact metric probability space for which the proposed ultrametric reduction fails, also answering [Zindulka, Question 5.8](https://arxiv.org/pdf/1802.08095v1#page=15).

## Lean coverage

The Lean library proves the common-subsequence argument for the closed restrictions used in the proof of Theorem 1.2, and the transfer of full mass to every positive-density fibre.

## Inputs from Sections 2 and 3

Let μ be a Borel probability on a metric space X. The closed sets Kᵢ lie in G, have positive mass and satisfy μ(Kᵢ) → 1. The parameter y may include the translate as well as the target point. The functions φₙ(y,x) represent the smoothing kernels evaluated at the finite random approximations. At each stage the kernels are integrable in x and bounded uniformly in y and x, with a bound allowed to depend on the sample and stage.

For each restriction i and each level n the probability of an exceptional event Eᵢₙ is bounded by δₙ, with finite sum. Almost surely, from some level onwards, every test outside its own exceptional event has successive normalised integrals differing by at most εₙ for every y, with ∑ εₙ finite. We assume the stage integrals converge pointwise to g(y) for μ and to hᵢ(y) for the normalised restrictions. These assumptions hold on one full-probability event for all tested indices and parameters.

## Formal conclusions

[FullFibres.lean](../../formal/FullFibres.lean) contains six theorems.

* `common_tail` produces, almost surely, a common starting level and infinitely many indices passing every later stage. Its proof bounds the event that all sufficiently late indices fail at some stage by the sum of the tail probabilities. Independence and a union bound over tests are unnecessary.
* `fixed_stage` bounds the error for the unnormalised restriction by a kernel bound times 1 − μ(Kᵢ). `tail_error` and `uniform_limits` pass from the finite stages to uniform convergence along the selected subsequence. The same increment bounds pass to the unrestricted integrals.
* `mass_one` applies the closed-set Portmanteau inequality to a sequence σₘ converging weakly to ν. For g(y) > 0 the inputs are cₘ → g(y) and cₘ σₘ(Kᵢ) → μ(Kᵢ)hᵢ(y) for each i. In the paper σₘ is the normalised restriction over a shrinking output ball and cₘ is its original mass divided by the ball volume. Lean proves the quotient limit and the lower bound on ν(Kᵢ).
* `all_positive_fibres` joins these steps. Almost surely a single strictly increasing u gives μ(Kᵤ₍ⱼ₎)hᵤ₍ⱼ₎ → g uniformly in y. On the same event, **every** y with g(y) > 0 and **every** weak limit satisfying the density tests above has ν(G) = 1. No almost-everywhere exception in y is introduced.

This is the unnormalised restriction version needed in Section 3. The general weakly convergent family in Lemma 2.1, the construction and probability bounds for the random perturbations, identification and smoothness of the densities, existence of the conditional limits and the two local density limits for shrinking balls, the ball estimates, dimension theory and prevalence arguments remain in the manuscript.

[Statement.lean](Statement.lean) specialises the result to the geometric bound δₙ = 2⁻⁽ⁿ⁺²⁾ and displays all hypotheses. [Audit.lean](Audit.lean) scans every declaration in the project module and its transitive axiom dependencies.

## Verification

From the repository root with the pinned toolchain, run

```sh
lake build FullFibres
lake env lean -j1 -DwarningAsError=true papers/full-dimensional-fibres/Statement.lean
lake env lean -j1 -DwarningAsError=true papers/full-dimensional-fibres/Audit.lean
lake env leanchecker -v FullFibres
```

Build the article with three passes of pdfLaTeX.
