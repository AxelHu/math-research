<!-- 230 probability -->
# When do rare tests add pairwise?

Preprint #230 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX](paper.tex) · [Numerical checks](../../tools/check_rare_levels.py) · [Lean](../../formal/RareLevels.lean)

## The additivity test

The first test has weight $l=1-\varepsilon$. The remaining weights are $\varepsilon w_j$ with $\sum_j w_j=1$. Write $a$ for the first height budget, $b_j$ for the others and $E=\log(1/\varepsilon)$. Fix the number of tests and $q>1$. The budgets and all relative rare weights can vary as $\varepsilon$ tends to zero.

The gain $K_{\boldsymbol m}-1$ is asymptotic to the sum of the separate binary gains exactly when

$$
\frac{1-\max_j w_j}{\sum_j w_j\min(a b_j,E)}\longrightarrow0.
$$

Theorem 1 gives this test and a positive excess when the denominator stays bounded and at least two relative weights survive. Theorem 3 gives a uniform transition estimate. Theorem 8 describes the first coefficient for every fixed budget vector by a finite variational formula. Section 1 includes an example with three different scales of rare weights.

For two rare indicators and fixed $a$, put $p=q/(q-1)$. Theorem 2 gives

$$
K_{a,1,1}(l,\varepsilon w_2,\varepsilon w_3)=
1+\varepsilon\big[q^{p-1}a+K_{1,1}(w_2,w_3)-1\big]+o(\varepsilon).
$$

The extra term comes from mixing the two rare tests with each other. At $q=2$ and equal rare weights it is $(\sqrt 2-1)^2$. The finite upper bound (6) applies to every $a$, and the common-row calculation in Lemmas 11–12 covers the entire range $q>1$. The general estimate for more than two rare columns in Lemma 10 uses $q\ge2$.

## Dependencies and scope

The binary profile and its attainability are from preprint #202. The two-column transition and the slope-grid estimates are from preprint #220. The version of preprint #226 used here is the original *The two smallest height budgets*, with TeX SHA-256
~~~text
c9631912c69709964ea0db7a889b2a712d7d5df9911e07678d3d90859a0fb781
~~~
Its Theorem 1 supplies finite-budget attainment. Its Theorem 2 yields convergence as the budgets grow at each fixed positive weight vector. The fixed-weight lower comparison there is not assumed to be uniform at the boundary. A relative loss estimate throughout the dense range in higher dimensions remains open.

## Reproducing the checks

From the repository root, using Python 3.11 or later and its standard library, run

~~~sh
python3 -B tools/check_rare_levels.py
cd papers/rare-levels
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The finite check at order two enumerates the eight undominated assignments and encloses square roots by integer arithmetic. It certifies a joint gain above $2.03\varepsilon$ and a sum of optimal binary gains below $2.01\varepsilon$ for $\varepsilon=16^{-4}$. The check also gives outward-rounded enclosures along a sequence tending to the exact asymptotic coefficient.

Two other checks use floating point. One constructs three different rare scales and evaluates the hinge increments with the exponential factors cancelled. The other enumerates assignments in 384 unnormalized tables with two positive first heights. It checks each charge, both regional cost bounds, the root inequality and the powered inequality at eight orders from $1.1$ to $5$.

[Addendum on two rare scales](README-two-scales.md) · [Finite checks](../../tools/check_two_rare_scales.py)

## Verification in Lean

[Standalone statements](Statement.lean) and [audit](Audit.lean) accompany the entry point.

- [Correction](../../formal/RareLevels/Correction.lean) proves **Two.Rows.finite_correction**, the finite upper bound (6) with a feasible binary witness in place of its supremum. It accepts arbitrary positive weights $l,\varepsilon,w,v$ with $w+v=1$, real conjugate orders, a finite first alphabet and one positive root height for each rare test. The input has assignment cost at most one. Both assignments of the witness have cost exactly one. The witness is constructed with the imported profile theorem of #202.
- [Rows](../../formal/RareLevels/Rows.lean) records all three possible nonempty rare supports at each first height, including height zero. The fields **l**, **r**, **m** are their masses. **main** combines first-only rows. Unused slots and a vanishing first column are allowed. [Send](../../formal/RareLevels/Send.lean) constructs the assignments needed for the proof, and [Value](../../formal/RareLevels/Value.lean) identifies the objective. [Adaptive](../../formal/RareLevels/Adaptive.lean), [Midpoint](../../formal/RareLevels/Midpoint.lean), [Coupled](../../formal/RareLevels/Coupled.lean) and [Bound](../../formal/RareLevels/Bound.lean) give the power deduction, common-row inequality and summation. The argument from raw rows is deterministic.
- [Witness](../../formal/RareLevels/Witness.lean) proves the six-row separation in Section 7. It handles all $3^6$ column choices by reduction to the eight undominated scores. The comparison uses the supremum of binary costs in the effective four-entry model. [Binary](../../formal/RareLevels/Binary.lean) gives a direct bound even when the two entries of the common atom are allowed to vanish independently.
- [Cone](../../formal/RareLevels/Cone.lean) proves the general regional inequality for $q\ge2$ on a measure space, given a grouped support representation, its assignment inequalities and the first and hinge moment formulas. [Axis](../../formal/RareLevels/Axis.lean) proves the pasting and axis estimates. [Scales](../../formal/RareLevels/Scales.lean) extracts the simultaneous exponents and leading coefficients from a finite-dimensional logarithmic system. [Sparse](../../formal/RareLevels/Sparse.lean) checks the separated slots and the per-row coefficient.
- [Criterion](../../formal/RareLevels/Criterion.lean) proves the final compactness argument for the additivity test, conditional on the uniform error and the vertex and positive-gap statements at bounded scale.

The reduction of arbitrary measure spaces to finite tables, distributional identities, transition asymptotics, full limit formula and complete proof of the additivity theorem are in the paper. The finite theorem uses positive weights. The boundary extension by continuity is also in the paper.

With Lean and mathlib v4.29.0, the only other repository modules imported are **TwoIndicators.Paths** and its dependency **TwoIndicators.Norm**. With the library registered, run from the repository root

~~~sh
export LEAN_NUM_THREADS=1
lake build RareLevels
lake env lean -j1 -t0 -DwarningAsError=true papers/rare-levels/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/rare-levels/Audit.lean
~~~
