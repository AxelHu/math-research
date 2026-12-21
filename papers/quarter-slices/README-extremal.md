# Three criteria for the largest dimension of a Gaussian slice

Addendum to [preprint #218](README.md) · [PDF](extremal-slices.pdf) · [TeX](extremal-slices.tex) · [Finite checks](../../tools/check_extremal_slices.py)

For the 169-digit Gaussian grid let $M_n$ be the largest number of level-$n$ cells hit by one line. The largest Assouad and upper box dimensions of slices both equal

$$
s_*=\inf_{n\ge1}\frac{\log M_n}{n\log125}.
$$

For almost every direction some offset realizes both maxima. Theorem 2 expresses the same value by a stationary conditional entropy rate. Theorem 3 gives two finite tests for a strict upper bound, using outer disks and either the largest count or the mean of its logarithm over directions. The tests concern actual prefixes. The appendix in the main paper optimizes an earlier transition graph.

The standard-library script checks the first-level global disk maximum with exact quadratic surds and checks two normals at depth two with integer projections. It counts each occupied prefix once, including at contacts of closed intervals. These diagnostics give neither an effective stabilization time nor a numerical value of $s_*$. The dimension attainment assertion concerns upper box and Assouad dimensions only.

## Reproduction

From the repository root, use Python 3.10 or later and a standard TeX installation.

~~~sh
python3 -B -O tools/check_extremal_slices.py
cd papers/quarter-slices
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error extremal-slices.tex; done
~~~

The addendum has a written proof and a finite check. The Lean coverage described in the [main paper's guide](README.md) applies to the main paper.
