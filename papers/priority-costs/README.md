<!-- 206 analysis -->
# Two local transitions for equally weighted indicator tests

Preprint #206 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX](paper.tex) · [Exact certificate](../../tools/check_priority_costs.py)

For $2\le n\le9$ at order two, give each of the $n$ measurable indicator tests weight $1/n$. For fixed positive heights $h_i$ (inverse costs), maximize the ratio of the mixture cost to the best disjoint assignment cost over all spaces and choices of the tests.

Normalize the heights to have mean one and sort them from largest to smallest. For heights sufficiently close to equality, the maximizing masses of the nonempty membership sets are unique up to a common factor. Proposition 4 gives them by a linear system of dimension at most seven.

| Labels | Leading loss from equal heights | Optimal priority orders at the maximizing masses |
|---|---|---|
| 2 through 7 | A positive multiple of the squared Euclidean deviation | All |
| 8 | A positive multiple of the centered sum of the top three | All |
| 9 | A positive linear combination of centered sums on 123, 124 and 123456 | If $h_3>h_4$, every order except those ending in the set 123. If $h_3=h_4$, all orders. |

The proof identifies the failure of a proposed distribution of orders for nine labels. The probability of ending in the set 123 would have to be between $-0.0017$ and $-0.0016$. Moving part of the dual weight to 124 sets it to zero and allows a compatible flow on all remaining chains. Proposition 7 gives uniform two-sided control of the loss under perturbations of the maximizing masses.

The result is local in relative heights and global in the underlying test model for each height vector in the neighborhood. The existence proof gives no explicit neighborhood radius.

## Verification

Run from the repository root with Python 3.10+ and a standard TeX Live installation.

~~~sh
python3 -B tools/check_priority_costs.py
cd papers/priority-costs
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The checker uses integer square roots, rational intervals and integer edge flows. Each output flow is verified by exact vertex sums and positive reserves. Lemma 5 transfers the finite certificates to the algebraic marginals. The local arguments for varying heights and the stability estimates are proved in the paper.

## Formal verification

[Lean library](../../formal/PriorityCosts.lean) · [Coverage](Lean.md) · [Statements](Statement.lean) · [Audit](Audit.lean)

For eight labels the library proves the negative triple mass and the projection loss. For nine labels it derives the alternating sum obstruction, the forced transfer bound and the zero terminal weights from the stated dual equations on actual permutations. The simultaneous realization of the remaining marginals and the perturbation results use the exact checker and the manuscript arguments.
