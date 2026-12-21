# Comparing two return grids and choosing a common window

Addendum to [preprint #268](README.md) · [PDF](common-windows.pdf) · [TeX](common-windows.tex) · [Finite checks](../../tools/check_common_windows.py)

Let $X$ have a circle law invariant under multiplication by two and three, and let $Y_k$ be the nearest $k$-division point. No ergodicity or positive entropy is assumed.

- Section 2 compares $Y_k$ and $Y_\ell$ for $1\le k\le\ell$ with $(\ell,6)=1$. The word length is charged only to the later Fourier defect. The kernel is formed after passing to $m=\ell/\gcd(k,\ell)$. The comparison can be summed on a subsequence and allows unbounded jumps in prime exponents.
- Section 3 keeps $d=\operatorname{ord}(kY_\ell)$ as a random variable. It bounds the expected logarithmic proportion of occupied residues on a good return event by $C D(k)$. The proof uses a single averaging rectangle for all possible $d$.
- Section 4 proves a weak $(1,1)$ inequality for a sample-dependent choice of one pair $(\ell,N)$. Nonnegative weights are summed on the same window before the supremum is taken.

The inputs are the concentration theorem in [preprint #224](../return-entropy/README.md), plus the kernel and fiber estimates in the [main paper](README.md). The periodic approximation theorem and the almost-everywhere assertions for irrational points remain in Sections 4–5 of the main paper.

The finite checks use exact arithmetic for kernel orbits, binary tree encodings, grid perturbations and maximal averages on finite invariant arrays. They do not prove the concentration theorem or any infinite-sequence implication.

## Reproduction

From the repository root, use Python 3.10 or later and a standard TeX installation.

~~~sh
python3 -B -O tools/check_common_windows.py
cd papers/sparse-returns
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error common-windows.tex; done
~~~

The addendum has a written proof and a finite check. The Lean coverage described in the [main paper's guide](README.md) applies to the main paper.
