<!-- 238 probability -->
# Spectral approximation, rational atoms and discrete entropy

Preprint #238 by AxelHu, with Codex. [PDF](paper.pdf) · [TeX](paper.tex) · [Finite checks](../../tools/check_spectral_thresholds.py) · [Lean entry point](../../formal/SpectralThresholds.lean)

## What the error bounds force

Let $T x=b x\bmod 1$ with an integer $b\ge 2$. For a $T$-invariant probability $\rho$, write $E_m$ for the best $L^2(\rho)$ error when approximating $\exp(2\pi i x)$ by a sum of at most $m$ Koopman eigenfunctions. Let $s_m$ be nonnegative and nonincreasing with limit zero. Every rank starting at one is constrained by $E_m^2\le s_m$.

| Conclusion for every law satisfying the bounds | Necessary and sufficient test |
|---|---|
| Pure atomicity | $\sum_m s_m<\infty$ |
| Finite discrete entropy | $\sum_m s_m\log(1+m)<\infty$ |
| Finite moment of order $0<\beta\le 1$ of $I_\rho(X)$ | $\sum_m s_m\log^\beta(1+m)<\infty$ |
| Finite moment of order $\beta>1$ of $I_\rho(X)$ | $\sum_m s_m m^{\beta-1}<\infty$ |

Here $X$ has law $\rho$ and $I_\rho(X)=\log(1/\rho(\{X\}))$. When a test fails there is a counterexample satisfying $E_m^2=o(s_m)$. For a failed moment test, a single atomic example diverges at the prescribed order and passes every lower-order spectral test. For $0<\beta\le1$ the same test characterizes finiteness of the moment of order $\beta$ of the log period for all atomic members of the class. At orders above one our grid example has finite log-period moments of all positive orders.

The tests quantify over a class of laws. Section 6 includes a particular finite-entropy law whose actual squared errors have divergent sum. The entropy here measures the information of the entire point. Theorem 2 treats ergodicity separately. An ergodic law off a single cycle satisfies $\limsup_j 2^j E_{2^j}^2\ge 1/(8b^2)$. At infinitely many ranks within any prescribed unbounded set, an ergodic nonatomic example can have errors as small as prescribed.

The paper continues the single-multiplier part of [preprint #224](../return-entropy/paper.pdf). It proves its results independently of the two-multiplier arguments. The bibliography gives the related spectral work of Burton and Juschenko and background on odometers.

## Verification in Lean

[Statement.lean](Statement.lean) checks the main formal interfaces independently. [Audit.lean](Audit.lean) visits every declaration in the entry and its 34 local modules. There are no other repository dependencies.

- **Atomicity and the ergodic lower bound.** [Systems](../../formal/SpectralThresholds/Systems.lean) defines a finite set of distinct unit eigenvalues and square-integrable eigenfunctions, allowing zero components. [Best](../../formal/SpectralThresholds/Best.lean) takes the infimum of the squared errors. This permits arbitrarily small slack without a minimizer hypothesis. [Atomic](../../formal/SpectralThresholds/Atomic.lean) proves **summable_atoms** for the actual circle, a probability invariant under the multiplier and any summable upper bound on the infimum at every positive rank. Almost every point has positive mass, is rational and has a positive period. [Cycle](../../formal/SpectralThresholds/Cycle.lean) proves **ergodic_dyadic_gap** with the stated constant, including full mass on a single cycle and equality of the masses there in the periodic alternative. The conditional version [Period](../../formal/SpectralThresholds/Period.lean) works for arbitrary dyadic approximants. These results formalize the forward atomicity implication of Theorem 1 and the lower bound in Theorem 2.
- **Prediction and coding.** [Predict](../../formal/SpectralThresholds/Predict.lean) proves Lemma 7 with a finite discounted minimization and the same forecast for every compatible orbit. [Round](../../formal/SpectralThresholds/Round.lean) and [Update](../../formal/SpectralThresholds/Update.lean) give the exact symbol means, second moments, sparsity and the sums over sampled times before applying a projection kernel. [Absorb](../../formal/SpectralThresholds/Absorb.lean) proves the finite weighted estimate underlying (11) from the recurrence. [Messages](../../formal/SpectralThresholds/Messages.lean) and [Moment](../../formal/SpectralThresholds/Moment.lean) prove (14) and the positive surplus moment estimate for every fixed public design and arbitrary stochastic encoding.
- **Counterexample parameters.** [Divergence](../../formal/SpectralThresholds/Divergence.lean) proves summability equivalence for weighted decrements under doubling. [Critical](../../formal/SpectralThresholds/Critical.lean) and [Witness](../../formal/SpectralThresholds/Witness.lean) prove the normalization rule of Lemma 12, its logarithmic partial sum bound, preservation of divergence, and the implication from a suitable dyadic error profile to the all-rank and little-oh bounds. [Labels](../../formal/SpectralThresholds/Labels.lean) constructs nonsummable probabilities capped at one half for any nonsummable envelope. It assumes the dyadic estimate (16) when deriving the conclusions for the error profile. The Lean sequences start at zero. The one unused entry does not affect summability, and all error constraints start at one.

The paper proves the spectral projection and sampling argument, the coding length estimates, the exhaustion over cycles, the construction and spectral analysis of the infinite odometer, and the grid and Fourier examples. These parts and the complete information-moment theorem remain outside the formal proofs.

## Reproduction

Python 3.11 or later with the standard library, pdfLaTeX, Lean and mathlib v4.29.0 suffice. After registering the library, run from the repository root

~~~sh
python3 -B tools/check_spectral_thresholds.py
export LEAN_NUM_THREADS=1
lake build SpectralThresholds
lake env lean -j1 -t0 -DwarningAsError=true papers/spectral-thresholds/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/spectral-thresholds/Audit.lean
cd papers/spectral-thresholds
export SOURCE_DATE_EPOCH=1797746400 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The script checks integer fourth-moment counts on 170 grids, probability and envelope inequalities over finite label sets, orbit prediction and symbol updates, overlapping grids, private randomization for 2,048 decoder/design pairs, and 757,350 message-count estimates. Residue counts and the relevant probability masses use integer or rational arithmetic. Fourier coefficients, logarithms and real moments are tested numerically. The script checks finite instances only.
