# The second correction for two rare tests at different scales

Addendum to [preprint #230](README.md) · [PDF](two-rare-scales.pdf) · [TeX](two-rare-scales.tex) · [Finite checks](../../tools/check_two_rare_scales.py)

Keep the budgets $(a,b,c)$ fixed and use weights $(1-\varepsilon,\varepsilon\eta,\varepsilon(1-\eta))$. For $q\ge2$ write $p=q/(q-1)$ and $c_q=q^{p-1}$. As $\eta$ tends to zero, the coefficient from Theorem 8 of the main paper satisfies

$$
V_{a,b,c}(\eta,1-\eta)
=c_q a[b\eta+c(1-\eta)]+c_q b\eta+o(\eta).
$$

With both small parameters tending to zero, the same expansion of $(K_{a,b,c}-1)/\varepsilon$ holds when $\log(1/\eta)=o(\log(1/\varepsilon))$. The upper estimate only needs $\varepsilon=o(\eta)$. The construction for the lower estimate works at all real $q>1$ under the logarithmic separation condition.

The script uses exact integer comparisons and dyadic square-root enclosures. It examines all switchable assignments for four explicit three-column tables, bounds the values of those tables and checks the prefix inequalities on short lists. The limiting theorem also uses the existence of the first-order coefficient in the main paper. None of the finite examples is claimed to maximize the value at its particular weights.

## Reproduction

From the repository root, use Python 3.10 or later and a standard TeX installation.

~~~sh
python3 -B -O tools/check_two_rare_scales.py
cd papers/rare-levels
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error two-rare-scales.tex; done
~~~

The addendum has a written proof and a finite check. The Lean coverage described in the [main paper's guide](README.md) applies to the main paper.
