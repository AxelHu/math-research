<!-- 335 probability -->
# Optimal probabilities under product section bounds

AxelHu, with Codex · Preprint 335 · [Paper](paper.pdf) · [TeX](paper.tex)

Fix a law $P$ on words and a reference law $q$. For every subset of coordinates, freeze the other coordinates arbitrarily and fill the free positions independently from $q$. An event must then have probability at most $a^m$ when $m$ positions are free. How large can its probability be under $P$?

The finite linear program first excludes letters with $q(s)>a$. It keeps both zero-cost letters and letters at equality. Its optimum $\Lambda$ is exactly multiplicative on independent blocks, and the largest admissible mass lies between $\Lambda$ and a polynomial fraction of $\Lambda$. A Hamming layer example explains why a loss can be necessary.

For a fixed fully supported source with asymptotic block comparison, the limiting exponent is within $e_m$ of $-m^{-1}\log_2\Lambda(P_m)$. For a quasi-Bernoulli law of constant $C$ the error is at most $(\log_2 C)/m$. The entropy formula admits ergodic optimizers even when the input source is nonstationary. The weak-constraint formula assumes a stationary fully supported quasi-Bernoulli source and $\max_s q(s)<1$. It identifies the slope with the greatest density of independently refillable sites. For a symmetric binary Markov chain with absolute correlation $u<1$ and fair reference law, this density is $(1-u)/(1+u)$.

The tests come from [independent tests on random subsets, Section 3](../dependent-overlaps/). The block comparison is the one in [Low-order dimensions, stationary laws and exact overlaps](../weighted-spectrum/), Sections 1 and 9.

## Formal scope

[Lean source](../../formal/SectionPrograms.lean) · [Statements](Statement.lean) · [Axiom audit](Audit.lean)

The formal development proves the multiplicativity assertion and the upper comparison in Theorem 1.1. A face is a vector of prescribed or free coordinates. The free entry has weight $b_s=q(s)/a$. The proof takes the normalized face inequalities and a zero-one function, derives the support restriction from one-coordinate faces, and bounds the event mass by the program. It proves the maximum is attained. For two finite coordinate types it splits the actual face products and proves equality of the joint optimum with the product of the two separate optima, including zero optima. No optimal solutions are supplied as assumptions.

Randomized rounding, the polynomial lower comparison, the entropy and stationary formulas, and the Markov estimates are proved in the paper.

## Verification

The [exact checks](../../tools/check_section_programs.py) use the Python standard library. They test primal and dual feasibility, complementary slackness, independent products, the common-level step in rounding, and finite Markov bounds. Compare the printed counts with the [reference output](checks_expected.txt).

From the repository root with Lean 4.29.0, run

~~~sh
lake build SectionPrograms
lake env lean -t0 -j1 -DwarningAsError=true papers/section-programs/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/section-programs/Audit.lean
lake env leanchecker -v SectionPrograms
python3 -B tools/check_section_programs.py | cmp - papers/section-programs/checks_expected.txt
cd papers/section-programs
for pass in 1 2 3; do pdflatex -no-shell-escape -halt-on-error paper.tex; done
~~~
