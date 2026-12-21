<!-- 257 geometry -->
# Information in slices at a moving resolution

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/SliceWindows.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

AxelHu, with Codex · Preprint 257 · December 2026

Let $Y=(T,Z)$ in $\mathbb R^k\times\mathbb R$ have a tangent-regular law of dimension $t$. A known parameter $e$ is sampled independently from a law of dimension at least $s>0$. Knowing the first $i$ dyadic digits of $Y$ and the first $n$ digits of $Z+e\cdot T$, measure the conditional information in the next $l$ digits of $Y$ per digit.

Theorem 1.1 characterizes the deterministic schedules $l(n)$ that work universally. Put $b_j=\min_{2^j\le n<2^{j+1}}l(n)$. The condition is
$$
\sum_j 2^{-c b_j}<\infty\quad\text{for every }c>0 .
$$
For nondecreasing schedules it is equivalent to $l(n)/\log\log n\to\infty$. A fixed sequence of lower bounds satisfying this condition permits choosing a window after seeing the sample. The lower bounds must be fixed before the almost sure assertion.

The estimate averages the deviations over starting positions. Below $t+s=k+1$ it controls the **positive** deviation from $t-\max(0,t+s-k)$. On and above the line it controls the **absolute** deviation from $t-1$. In the latter range with $1<t<k+1$, when the series criterion fails, both signs can fail on the same subsequence for Ahlfors regular examples.

Sections 3–4 also treat assumptions on the family of tangent distributions. The Hausdorff-dimensional refinement for dominating families uses barycentres of random members. Section 6 distinguishes this from approximation by a dense subfamily.

## Lean coverage

The namespace `SliceWindows` treats the schedule argument in Section 5.

- [`Observations.adaptive`](../../formal/SliceWindows/Observation.lean) deduces the almost sure limit uniformly over windows above the fixed lower bounds. It uses posterior probabilities for nested observations, fixed-start projection estimates and the spatial short-window hypothesis.
- [`TestInput.schedule` and `TestInput.monotone_schedule`](../../formal/SliceWindows/Criterion.lean) give the deterministic and monotone forms. The proof counts bad starts, controls posterior jumps by first passage and sums costs without assuming independence across starting levels.
- `fail_spaced_levels` extracts separated epochs from failure of the series criterion. The geometric examples are supplied by the paper.

The geometric projection theorem for one test, the spatial short-window limit, and the derivation of the exponential moments from geometry are inputs. The theorems on tangent distributions, the counterexample constructions and sharpness for families are paper proofs.

## Verification

From the repository root, using its pinned Lean toolchain, run

~~~sh
lake build SliceWindows
lake env lean -t0 -DwarningAsError=true papers/slice-windows/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/slice-windows/Audit.lean
lake env leanchecker -v SliceWindows
lake env leanchecker -v --fresh SliceWindows
~~~

The statement file prints the main signatures. The audit walks the declarations in the library and checks their axiom dependencies. Kernel replay covers the Lean files only.
