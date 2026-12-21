<!-- 213 probability -->
# Drifting orders and local fluctuations of Boolean layer sizes

AxelHu, with Codex · Preprint 213 · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PhaseLattices.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

We study the minority count under powers of the string probabilities approaching one. The gate calculation in [Preprint 205](../rare-gates/README.md) supplies the cost parameters. The first transition gives Gaussian fluctuations. A further change in the shortest vectors of a lattice governs total variation and the loss of entropy, even when the weak limit stays Gaussian.

The local comparison with a negative binomial law conditioned to be positive assumes $st\to\infty$ and $\ell_1\to\infty$. These assumptions apply along the sequence under consideration. The Diophantine criterion for the first transition concerns the full sequence.

## Lean coverage

[Lean source](../../formal/PhaseLattices.lean) · [Statements and checks](Statement.lean) · [Theorem dependencies](Audit.lean)

The module `PhaseLattices` proves the lattice estimates used in Lemma 5.1. The frequency is stored at `none` and the auxiliary integers at `some i`. There may be zero active costs. The squared length is $A h^2 + \sum_i D_i(h e_i-n_i)^2$ with $A,D_i\ge 0$. The input $L>0$ is any lower bound on the squared length of every nonzero vector.

* `residue_injective` and `packing` prove the closed-ball count $(1+2R/\sqrt L)^b$ in dimension $b=1+|\mathcal A|$. Reduction modulo $\lfloor 2R/\sqrt L\rfloor+1$ is injective on the ball. This argument includes the diameter boundary.
* `gaussian_tail` proves summability and bounds the sum over squared lengths at least $B$ by $K_{b,c}(1+2/\sqrt L)^b\exp(-cB/2)$ for $c>0$. The constant is defined by a convergent one-dimensional series. `tail_tendsto_zero` allows every coefficient to vary. `gaussian_tendsto_one` proves convergence of the full Gaussian sum to one when the squared minimum tends to infinity.
* `uniform_window` gives an explicit error from one for $0<u\le Cs/\alpha$, using $M=\min(1,1/C)L$ as the new lower bound. `shifted_window` gives the growth factor $(1+\sqrt{\alpha u/s})^b$ for every $u>0$, including $u=s+i$. In both statements $H=\log^2 r$ and the input coefficient is $A=\alpha/(sH)$.

These results concern the Gaussian majorant. The Diophantine equivalence, the cell characteristic function, Gamma estimates, passage to the periodic probability factor, and probabilistic and entropy limits remain manuscript proofs. The module depends only on mathlib.

## Verification

The script uses Python and mpmath 1.3.0. It checks tree and gate counts, local probabilities and identities of quadratic forms. Numerical comparisons of the two phases illustrate the limiting formulas.

Finite checks and reference outputs

* [phase lattices](../../tools/check_phase_lattices.py) · [reference output](phase_lattices_expected.txt)

From the repository root with the pinned toolchain, run

~~~sh
lake build PhaseLattices
lake env lean -j1 -DwarningAsError=true papers/drifting-orders/Statement.lean
lake env lean -j1 -DwarningAsError=true papers/drifting-orders/Audit.lean
lake env leanchecker -v PhaseLattices
python3 -B tools/check_phase_lattices.py | cmp - papers/drifting-orders/phase_lattices_expected.txt
cd papers/drifting-orders
for pass in 1 2 3; do pdflatex -halt-on-error paper.tex; done
~~~
