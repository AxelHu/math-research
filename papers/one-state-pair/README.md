<!-- 346 geometry -->
# Dimension and exact overlaps from one pair of common states

[PDF, 20 pages](paper.pdf) · [TeX](paper.tex) · [Lean](../../formal/OneStatePair.lean) · [Original inputs](../../formal/OneStatePair.lean#L103) · [Proof audit](Audit.lean) · [Verification](#verification)

Fix **one** ordered pair of active common states. At each sufficiently large length for which the pair has positive probability, use the conditional distribution of words for just this pair. These distributions recover the Hausdorff dimension of the coding measure and the second value of the quotient problem. If the minimizing family of subspaces is unique, the finite minimizer eventually agrees with it exactly.

This is a sequel to [Theorem 1.3.2 of Exact overlaps and dimension](../../monographs/exact-overlaps/revision-2026-12-26/README.md) and the [finite-state truncation results](../../monographs/exact-overlaps/quotients/states/README.md). The common state records what is recoverable from both halves separately. It may have countably many values and infinite entropy. The source is stationary ergodic on a finite alphabet, with law absolutely continuous with respect to the product of its past and future marginals.

## Reading one row

For a compatible family $V$, group two words together if their affine maps agree on the terminal affine hull modulo the initial subspace $V_s$. Let $B_m(V)$ be the entropy in bits of these classes given that the two endpoints are $s,t$. Starting from a base family $T$, minimize over $V\ge T$ the finite score

$$
  h(V)-h(T)+\frac{\ln 2}{\chi}\frac{B_m(V)}{m},
$$

where $h$ is the common rank and $\chi$ is the mean negative log contraction. For $T=0$ the limit of the minimum is the dimension of the full measure. For general $T$ it gives the dimension conditional on the initial state and projected along $T_s$.

* **Lengths.** One [period](../../formal/OneStatePair/PairPeriod.lean#L353) works for all pairs. Each pair has its own residue class. All admissible lengths lie in that class, and every sufficiently large length in the class is admissible.
* **Estimation.** The [row entropy](../../formal/OneStatePair/PairLaw.lean#L158) has the right rate for every fixed family. The [lower bound](../../formal/OneStatePair.lean#L68) holds uniformly over all families, including ones selected after seeing the length.
* **Finite search.** The [first list](../../formal/OneStatePair/PairSearch.lean#L133) contains every minimizer. Each member is forced by pairs of positive words, with the number of pairs bounded by the increase in rank. [At most twice as many candidates](../../formal/OneStatePair/PairSearch.lean#L180) suffice for [the second value](../../formal/OneStatePair/PairSearch.lean#L265), defined when there are at least two families. Two distinct minimizers count as a tie.
* **Deletions.** For fixed $V$ at score $f(V)$ and limiting minimum $D$, the same rank bound eventually supplies surviving witnesses if $f(V)+\delta\ln|\Lambda|/\chi<D+1$ and at most a fraction $\delta$ of this row is discarded. See the [finite criterion](../../formal/OneStatePair/PairLaw.lean#L224) and the [eventual assertion](../../formal/OneStatePair/PairLaw.lean#L247).

One needs the geometry, compatibility constraints and mean contraction exponent. This is a finite candidate theorem with the indicated geometric operations available. It does not supply a procedure to learn the state graph, read a state from finitely many letters or determine a sufficient length uniformly in the source and maps.

## Two proofs and one example

At width $L$, move the initial and terminal cuts across two windows around a central block of length $n$. Both rules use the [same entropy estimate](../../formal/OneStatePair/PairWindows.lean#L154).

* The [diagonal](../../formal/OneStatePair/PairLaw.lean#L336) moves the two cuts together. It uses a single length. The key steps are a [factorization on two independent paths](../../formal/OneStatePair/PairFrequency.lean#L293), [transfer across a cut](../../formal/OneStatePair/PairFrequency.lean#L431) and [aligned frequencies](../../formal/OneStatePair/PairPeriod.lean#L316).
* The [triangle](../../formal/OneStatePair/PairRecovery.lean#L326) uses all offsets and weights each conditional entropy by its event probability. The normalization is $n\pi_s\pi_t$. For numerical convergence take $L\to\infty$ and $L/n\to0$. For [identification under uniqueness](../../formal/OneStatePair/PairRecovery.lean#L156) one sufficiently large fixed width works for all sufficiently large $n$.

The [alternating source](../../formal/OneStatePair/Alternating.lean#L132) displays a deterministic phase and independent fair bits. For $f_{i,b}(x)=2i+b+rx$ with $0<r<1$ rational, every admissible row contributes one bit per letter before projection. The [dimension](../../formal/OneStatePair/Example.lean#L51) is $\min(1,\ln2/\ln(1/r))$. Equal-length positive words from different phases can coincide [exactly for three ratios](../../formal/OneStatePair/PairRational.lean#L286), $1/3$, $1/2$, $2/3$.

For any prescribed positive $n,L$, the choice $r=n/(2n+1)$ gives a [strict reversal](../../formal/OneStatePair/Example.lean#L324) on some pair. The triangle prefers the full direction while the exact row prefers zero at every admissible length. For $n\ge2$ there are [no equal-length overlaps even on the full alphabet](../../formal/OneStatePair/PairRational.lean#L304). The contraction varies with $n$ and the true gap tends to zero.

## When the lengths vary

Fix the endpoints throughout. A finite sample gives an entire conditional row at each observed positive length $m_j$ and assigns that row a nonnegative weight $w_j$. Omit zero weights. Repetitions are allowed. With $W=\sum_j w_j>0$ and $Z=\sum_j w_jm_j$, set

$$
  R_w(V)=\frac{\sum_j w_j B_{m_j}(V)}{Z}, \qquad
  \ell=\frac ZW .
$$

* **The criterion.** Divergence of $\ell$ is [necessary and sufficient](../../formal/OneStatePair/LengthCriterion.lean#L274) for a guarantee over all systems. More precisely, fix a sequence of samples with positive lengths and positive total weight. For every system and fixed active pair for which all positive-weight observations in every sufficiently late sample are admissible, the minimum at $T=0$ recovers the dimension in the limit if $\ell\to\infty$. Conversely, this universal assertion forces $\ell\to\infty$. A particular source may need much less.
* **Why it works.** At most $N/\ell$ of the letters occur in rows shorter than $N$. This gives a [uniform lower estimate](../../formal/OneStatePair/WeightedRows.lean#L186), [both score limits and the gap](../../formal/OneStatePair/MeanLength.lean#L272). [A single long row](../../formal/OneStatePair/MeanLength.lean#L205) supplies the tests even after pooled deletions satisfying the bound above. The share of each observation is $w_jm_j/Z$. Deletions may distinguish repetitions. No tests are needed for the base family.
* **Why the condition is sharp.** The [lag-one Cantor example](../../formal/OneStatePair/LengthCriterion.lean#L112) has $B_m(0)=(3m+1)/2$. Its [minimum](../../formal/OneStatePair/LengthCriterion.lean#L214) is $\min(1,(3/2+1/(2\ell))/\log_2 3)$. The extra half bit per word disappears precisely in the indicated limit.
* **Correcting the window.** Weight each offset by its endpoint probability and divide by the [total number of letters with those weights](../../formal/OneStatePair/WindowRatio.lean#L213). Then $n+L\to\infty$ suffices for [eventually nonempty windows](../../formal/OneStatePair/WindowRatio.lean#L195). Nonemptiness is automatic if $L\to\infty$, [even with $n=0$](../../formal/OneStatePair/WindowRatio.lean#L228). In the alternating source [the corrected minimum and second value](../../formal/OneStatePair/WindowRatio.lean#L297) are both exact in every nonempty window.

Compare [the two normalizations on page 18](paper.pdf#page=18). At positive central length $n$, the original ratio is $Z/(L^2n\pi_s\pi_t)$ times the corrected one. Only the entropy part of the score is rescaled. The rank stays fixed.

### A supplementary estimate for the window

The [mean length of a moving window](centre/README.md) is asymptotic to $n+L$ whenever the windows are eventually nonempty and $n+L$ tends to infinity. For diverging widths one can also replace the mean mass by the product of the two state probabilities. A three-phase example explains the limits of both replacements. The supplement has a [separate Lean proof](centre/Centre.lean#L303).

### Survival after deletion

[How many rows still work?](margins/README.md) The observation after Corollary 7.2 admits a quantitative version. For any survival fraction strictly below one minus the global deletion budget, long rows exceeding that fraction and individually forcing the target carry a positive share of the original letters. The [closed endpoint can fail](margins/Endpoint.lean#L174) even with the four maps of §7.3. The same supplement proves [stability of both infima](margins/Stability.lean#L101) when changing the window denominator.

### Worked examples

The [translation test](examples/ObservedTests.lean#L151) replaces a sparse witness by an independent list of observed differences. The [calculations for the two phases](examples/WorkedValues.lean#L34), [rare long words](examples/WorkedValues.lean#L134) and [empty central block](examples/WorkedValues.lean#L197) also have Lean proofs. The [guide](examples/README.md) explains how a single three-phase source exhibits two wrong choices of denominator. It includes the [case of equality](examples/WorkedValues.lean#L225) for both finite error bounds.

## Verification

Use Lean 4.29.0 and the repository's pinned Mathlib. From the repository root run

~~~sh
lake exe cache get
bash papers/one-state-pair/verify.sh
bash papers/one-state-pair/margins/verify.sh
bash papers/one-state-pair/examples/verify.sh
~~~

For the main verification script, after a build use `--after-build` to omit the Lake build or `--index-only` to check the declarations and dependencies without the full fresh kernel replay. The script also compares the two copies of the common quotient source. [The import adapter](../../formal/Quotients.lean) lets the monograph supplements and [paper 345](../ternary-projections/README.md) share those declarations in one Lean environment.

The original-input results derive the dimension formulas from the similarities and the stationary law, using the previous dimension theorem in Lean. [The audit](Audit.lean) checks 17 modules, 683 declarations including 516 proof constants, 169 entry types with axiom lists and ten dependency traces. The single-length and triangular routes each exclude the other's dedicated argument. The relative [one-dimensional formula](../../formal/OneStatePair/PairLine.lean#L152), the alternating example, the rational overlap classification and the nonuniformity example are also proved in Lean. The [weighted-sample theorem](../../formal/OneStatePair/MeanLength.lean#L285) uses the single-row estimate. Only the necessity argument needs the computation from paper 345.

The main audit covers the original scope on pp. 19–20. The [supplementary checks](examples/AuditExamples.lean) cover the span description and the numerical illustrations separately. The historical comparisons remain explanatory. The vector [figure](offsets.pdf) is included. Its [source](figure.py) uses ReportLab 4.4.9 and embeds its bundled Vera fonts. Rebuilding the paper with pdfLaTeX requires only the TeX file and the figure. For a reproducible build use `TZ=UTC SOURCE_DATE_EPOCH=1798329600 FORCE_SOURCE_DATE=1` and compile three times.

Axel Hu sponsored this work. AI systems carried out the research, writing and formalization. No human authorship is claimed.
