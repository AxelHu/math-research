<!-- 242 probability -->
# Finite concentration and information costs under spectral approximation

Preprint #242 by AxelHu, with Codex. [PDF](paper.pdf) · [TeX](paper.tex) · [Finite checks](../../tools/check_atomic_profiles.py) · [Lean entry point](../../formal/AtomicProfiles.lean)

## Results

Let $T x=bx\bmod 1$ for an integer $b\ge2$. Given a $T$-invariant probability $\rho$, write $E_n$ for the best $L^2(\rho)$ error of approximating the first character by at most $n$ Koopman eigenfunctions. Impose $E_n^2\le s_n$ at every positive rank for a nonincreasing sequence $s_n\downarrow0$.

* At logarithmic support size comparable to $m$, the largest possible mass left outside the retained atoms is comparable to
  $\min(1,\sum_{j\ge0}a_j n_j s_{n_j})$, where $n_j=m2^j$ and $a_j=\min(1,(j+1)/m)$. Constants depending only on $b$ can multiply the mass and the logarithmic size. Equation (4) gives a finite-support lower bound using the larger values $s_{n_j-1}$, even without decay of the budget.
* For any nonnegative, finite, nondecreasing, unbounded doubling cost $\Phi$ of the information $I=\log(1/\rho(\{X\}))$, the exact test for uniform integrability is $\sum_n W_\Phi(n)s_n<\infty$, where $W_\Phi(n)=\max_{1\le k\le n}\Phi(k\log(en/k))/k$. A divergent test admits an atomic counterexample with $E_n^2=o(s_n)$.
* An integrable common upper bound on the tails of $I$ requires and suffices that $\sum_n\log^2(1+n)s_n<\infty$. Uniform integrability of $I$ requires only one logarithm. Theorem 3 gives the power-weighted variants.
* At zero error $E_m=0$, the support has at most $b^m-1$ points. Every admissible shifted grid attains this number. Outside a common shifted grid the upper bound improves to $2(b^{m-1}-1)$.

## Verification in Lean

[Statement.lean](Statement.lean) checks the main signatures separately from the proofs. [Audit.lean](Audit.lean) checks all declarations including generated ones in the imported repository modules.

| Paper | Formal statement or scope |
|---|---|
| Theorem 1, equation (4) | **AtomicProfiles.envelope_lower** proves the full inequality on invariant circle probabilities of finite support, including a divergent series. **finite_lower** constructs one law at each finite horizon meeting every rank constraint. |
| Section 4 | **wordPoint_injective**, **wordLaw_invariant** and **wordLaw_energy** prove the digit construction and energy estimate. **mixture_all_ranks** proves the countable mixing lemma with the input energy bounds. The proof permits overlapping supports and shorter periods. |
| Theorem 1, upper bound | **finite_cover** proves the counting argument given the finite table of joint masses and the prediction, error and sparsity hypotheses. Its sample count at stage $j$ is $n2^j$. In the paper $n=Km$. |
| Theorem 2 | **weight_mono**, **weight_double** and **message_bound** prove the weight estimates and Lemma 7. In Lean the cost is extended to the whole real line by its value at zero on negative inputs. |
| Theorem 3 | **shannon_kernel** proves $j^2/8\le B_j\le j(j+1)/2$ for the critical kernel, with reversed index $i=j-h$. |
| Proposition 8 | **zero_support**, **exact_grid_or_gap** and **grid_attains** prove all parts for the actual topological support. A vanishing infimum suffices. The formal proof takes limits of annihilating recurrences and constructs the attaining Fourier packet explicitly. |

The reduction from arbitrary laws to the joint prediction table, the full upper bound, the general information-cost criterion including its converse, the intermediate optimizer asymptotics and the common-tail equivalence remain paper proofs. The formal input error is the infimum of squared norms, called **bestSq** in preprint #238. The comparison in Section 2 uses that preprint's atomicity and prediction results. No ergodicity assumption is used here.

## Reproduction

Use the repository versions of Lean and mathlib (v4.29.0), Python 3.11 or later with its standard library, and pdfLaTeX. The Lean library depends on **SpectralThresholds.Circle** and **SpectralThresholds.Best** from preprint #238. Their dependency closure contains 14 modules. Preprint #224 is cited for comparison. From the repository root after registering the Lean library, run

~~~sh
python3 -B tools/check_atomic_profiles.py
export LEAN_NUM_THREADS=1
lake build AtomicProfiles
lake env lean -j1 -t0 -DwarningAsError=true papers/atomic-profiles/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/atomic-profiles/Audit.lean
cd papers/atomic-profiles
export SOURCE_DATE_EPOCH=1797746400 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The Python checks pool cycle Fourier energies at equal frequencies, test every relevant rank of 48 finite mixtures, examine 84 full grids and one off-grid example, count short strings, and check 82,140 vectors of symbol counts for six doubling costs. Integer and rational arithmetic cover the combinatorial data, mixture weights, support calculations and critical kernel. For rational weights the script uses $40/(b-1)^2$ as a convenient upper bound on $4\pi^2/(b-1)^2$. Fourier transforms, logarithms, asymptotic optimizer tests and real cost evaluations use floating point. These checks cover finite instances.
