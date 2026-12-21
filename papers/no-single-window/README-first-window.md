# Finite observations and scheduled writes

Two addenda to [preprint #234](README.md), by AxelHu with Codex. Both use the three-letter system and the exact row observations of [preprint #248](../early-saturation/README.md). The addenda can be read separately.

## The first rate window from finite observations

[PDF](first-window.pdf) · [TeX](first-window.tex) · [Finite checks](../../tools/check_first_window.py)

Let $r_j=\sum_{i<j}N_i$ and $R_j(M)$ be the maximum number of terminal binary rows after $M$ fixed scalar observations. For $r_j=o(w(N_j))$, Theorem 1 gives the same continuous, nondecreasing curve for the prescribed width $w(t)/\alpha$ and for all finer widths. The hypothesis is automatic if one prescribed value is below $\log_B5$.

For each $M$ count the possible next $q$ rows of complete labels. Divide their maximum base-$B$ log count by $N_j$ and interpolate linearly in $q$ to get $P_{j,M}$. Put $G_{j,M}(x)=P_{j,M}(x)/x$ for $x>0$. The curve is

$$
\limsup_{j\to\infty}\max_{1\le M\le h_j}
G_{j,M}\left(\frac{w(MN_j)}{\alpha N_j}\right).
$$

Any integer cutoff satisfying $h_j(r_j+1)=o(N_j)$ and $\log_2 R_j(h_j)=N_j-o(N_j)$ works. The proof gives $h_j=r_j^2$ directly. A shorter cutoff follows from #248. The count can also use a vector of $q$ exact scalars, with one observation per row. Proposition 5 transfers finite histories across stages. The comparison of first hitting times needed for a window joining $\log_B3$ and $\log_B5$ remains open.

## Fixed-weight cancellation and the cost of scheduled writes

[PDF](scheduled-writes.pdf) · [TeX](scheduled-writes.tex) · [Finite checks](../../tools/check_scheduled_writes.py)

Theorem 1 gives a sharp convolution bound on one Hamming layer. Theorem 4 proves that the number of rows to reach a fixed positive terminal entropy has order $2^j/(\log j)^{\log_6(96/67)}$ for the specified two-row schedule with common colors, disjoint enlarged supports and a polynomial-size dictionary per site. Corollary 6 retains a weaker lower bound without the common colors. The [unrestricted lower bound in preprint #250](../delayed-fibres/README.md) applies to a larger class of histories. The addendum makes no assumption that all histories admit these schedules.

## Reproduction

Run from the repository root with Python 3.10 or later and a standard TeX installation.

~~~sh
python3 -B -O tools/check_first_window.py
python3 -B -O tools/check_scheduled_writes.py
cd papers/no-single-window
for name in first-window scheduled-writes
do
  for i in 1 2 3
  do
    pdflatex -interaction=nonstopmode -halt-on-error "$name.tex" || exit 1
  done
done
~~~

The first script checks the change of labels, direct matrix counts, and a transfer with short synthetic delays. The second checks the finite difference sets, signed tables through dimension five and sharp product examples. Both papers have written proofs. The [Lean coverage for #234](README.md) applies to the main paper.
