# Sparse carries and local approximation for two circle multipliers

Addendum to [preprint #240](README.md) · [PDF](local-transport.pdf) · [TeX](local-transport.tex) · [Finite checks](../../tools/check_local_transport.py)

For $P=h-1,\ Q=2h-1$ and any jointly invariant circle law of energy $\mathcal E=\int\|y\|^2\,d\nu$, the theorem takes $m\ge C\log(2h)$ and $R=(S+1)^2$ with $R\log(2m)\le cm$. Outside a set of probability at most $Cm^2\mathcal E/(S+1)$ it gives
\[
 \|q(2h)^m(4h)^k y\|\le h^{-m},
 \qquad k=k(S)=O(R),\qquad 1\le q\le\exp(CR\log(2m)).
\]
The integer $q$ can vary with $y$. The exponent $k$ is uniform. This is an approximation statement. There is no conclusion that a general invariant law is supported on a grid.

Sections 2–6 prove the approximation by using the sparse carries of the heat equation. The essential order of operations is to turn divisibility into exact vanishing on interior coefficients before using the conjugated operator. The rational-layer corollary in Section 7 additionally uses Theorem 1 and the lemma in Section 3 of [preprint #258](../two-strips/README.md). Its two-parameter estimate complements the uniform $1/\log(2b)$ bound when $\log b$ is comparable to $(\log h)^2$.

The standard-library script reconstructs the heated coefficients and integrality on finite arrays, compares two expansions of the elimination operator, and checks the geometric recurrence and leading derivative formula with rational arithmetic. These examples do not test the asymptotic constants or prove the Wronskian bounds.

## Reproduction

From the repository root, use Python 3.10 or later and a standard TeX installation.

~~~sh
python3 -B -O tools/check_local_transport.py
cd papers/optimal-grids
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error local-transport.tex; done
~~~

The addendum has a written proof and a finite check. The Lean coverage described in the [main paper's guide](README.md) applies to the main paper.
