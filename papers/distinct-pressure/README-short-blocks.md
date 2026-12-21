# Four-disk graphs and information from short guards

Addendum to [preprint #246](README.md) · [PDF](short-blocks.pdf) · [TeX](short-blocks.tex) · [Finite checks](../../tools/check_short_blocks.py)

Sections 1–2 refine the graph estimate of Lemma 2.1. Write $H$ for the displacement exponent and $0<\theta\le1$ for the permitted excess in the number of edges per vertex. Edge errors at most $2^{-C(H+1)/\theta}$ give at most $(1+\theta)N$ unoriented edges. Both directions are tested on their own allowed disks. The coupling corollary applies to arbitrary probability spaces with holomorphic states bounded on a common domain. A Möbius loop attains density one with zero error under these abstract hypotheses.

Sections 3–4 use the fixed-pair estimate in the proof of Proposition 3.2 of the main paper. For two independent draws conditional on the same report and auxiliary data, the expected number of differing fine labels is bounded by $\mathrm H(Z\mid F)/(\gamma L)$, where $L$ is the minimum number of random slots per guard. This gives two alternatives.

- With no lower bound on atom masses one gets a multiplicative factor $1+O(n/L)$ and an additive error for each coordinate that splits. For independent identically distributed targets the errors after division by the number of coordinates sum to at most $2\cdot 2^{-2n}$ on a nested ladder.
- With independent targets of atom masses at least $2^{-b_0n}$ one gets a purely multiplicative comparison, with a constant depending on $b_0$.

The second argument uses the analytic hypotheses and report precision of Section 3 of the main paper. It does not require the improved graph bound. The short-guard estimate does not by itself give asymptotically lossless information transfer at a fixed ratio $L/n$.

The script enumerates pairs of partial injections on at most four vertices and tests pruning at $\theta=1/d$ for $d=2,3,4,5$. It checks the commuting loop matrices over the rationals. The entropy tests use finite erasure models with both independent and correlated targets, exact probability tables and certified logarithm intervals. They test the finite inequalities separately from the analytic construction.

## Reproduction

From the repository root, use Python 3.10 or later and a standard TeX installation.

~~~sh
python3 -B -O tools/check_short_blocks.py
cd papers/distinct-pressure
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error short-blocks.tex; done
~~~

The addendum has a written proof and a finite check. The Lean coverage described in the [main paper's guide](README.md) applies to the main paper.
