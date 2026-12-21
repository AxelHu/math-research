# Optimal test heights when one column has one positive level

Addendum to [preprint #220](README.md) · [PDF](one-column.pdf) · [TeX](one-column.tex) · [Finite checks](../../tools/check_one_column.py)

For every real $q>1$, both positive weights and every integer $k\ge1$, Theorem 1 determines the unique normalized support function attaining $K_{1,k}$. Two alternating interval means compute the contacts and crossings. Iterating from zero and infinity gives converging bounds. Theorem 2 characterizes equality in $K_{a,b}\le K_{1,ab}$ by an exact factorization of the optimal crossings. The crossings are ratios of the $\beta$ powers of positive test heights.

Proposition 3 gives a posteriori bounds on the value. Proposition 4 treats strict monotonicity with respect to the weight ratio and the opposite monotonicity after rescaling. The reduction is given directly for two columns and agrees with Sections 2 and 3 of the main paper.

The Python verifier uses the standard library. It reads eight lists of rational trial points from the source and checks both fixed point inequalities, the objective enclosures and representative weight comparisons. Rational powers are enclosed by integer comparisons. The displayed decimals in the article are outward bounds on $K_{1,k}$, after taking the $p$-th power.

## Reproduction

From the repository root, use Python 3.10 or later and a standard TeX installation.

~~~sh
python3 -B -O tools/check_one_column.py
cd papers/finite-height-deficit
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error one-column.tex; done
~~~

The addendum has a written proof and a finite check. The Lean coverage described in the [main paper's guide](README.md) applies to the main paper.
