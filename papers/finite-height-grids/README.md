<!-- 226 analysis -->
# The two smallest height budgets

Preprint #226 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX](paper.tex) · [Numerical checks](../../tools/check_finite_height_grids.py) · [Lean](../../formal/FiniteHeightGrids.lean)

## Results

Each of $n\ge2$ nonnegative tests has a budget $m_i$ for its number of positive values. Zero is free. Fix the positive mixture weights and $q>1$. Theorem 1 gives attainment and a strict gain whenever any one budget is increased. It also gives strict improvement when all columns use a single common alphabet and that alphabet gains one level.

Order the columns by $m_1\le m_2\le\cdots\le m_n$. For fixed $q,n,\lambda$, the loss from the unrestricted optimum satisfies

$$
K_\infty-K_{\boldsymbol m}\asymp_{q,n,\lambda}(m_1m_2)^{-2}.
$$

The lower bound is from preprint #220. The new upper bound is uniform in the weights. It approximates the entire positive part of the $\ell^p$ unit sphere by a finite sum of maxima, with $p=q/(q-1)$. The two smallest budgets can grow at different rates, and the smallest can remain one. With equal budgets the loss has order $m^{-4}$, also for a common alphabet. The equal-budget construction can alternatively use independent columns.

The result gives the order for fixed positive weights. The leading constant in higher dimensions and a uniform relative estimate when weights vanish are separate questions.

## Verification

At the repository root, using Python 3.11 or later and the standard library, run

~~~sh
python3 -B tools/check_finite_height_grids.py
cd papers/finite-height-grids
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The arithmetic check starts from the equal-weight three-indicator optimizer at $p=q=2$ in preprint #210. In each row use two copies of half the original mass. Replace each positive level $h_i=U_i^{1/2}=1$ by $1\pm t b_i$. Each copy has 24 undominated assignments, so there are 576 pairs. All comparisons to the original cost use integers in the basis $1,\sqrt2,\sqrt3,\sqrt6$.

| $b$ | Cost unchanged at $t$ | Cost higher at $t$ |
|---|---:|---:|
| $(1,0,0)$ | 0.222389 | 0.222390 |
| $(1,-1,-1)$ | 0.112569 | 0.112570 |

The cost as a function of $t$ is the maximum of convex quadratics. It is even and nondecreasing on the positive half-line, so these are brackets for the endpoints of the corresponding intervals of constant cost. For example, splitting the first column alone at $t=1/5$ raises the value from approximately $1.2818817842$ to $1.2880525563$. The displayed values of the quotient use floating point. Strict increase follows from the nonproportional vectors in the mixed rows and the exact cost certificate.

The other checks are numerical diagnostics. They compare independent logarithmic grids at matched maximum budgets in dimensions three and four, then sample correlated three-column grids computed from the explicit ratio density. They use finite windows, fixed spacings per column and finitely many directions. The proof in the paper uses adaptive grids and controls all directions at once.

## Lean

[Explicit](../../formal/FiniteHeightGrids/Explicit.lean) states the original quotient for finite probability spaces directly in terms of row masses, heights $h_i=U_i^{1/p}$ and assignments. The theorems **finite_columns** and **finite_shared** prove attainment on both sides and a strict increase of the maxima. The exponents $p,q>1$ may be chosen independently. The [standalone statements](Statement.lean) display the two budget conventions, and the [audit](Audit.lean) traverses all local declarations.

- [Strict](../../formal/FiniteHeightGrids/Strict.lean) gives a strict improvement of any finite nonempty model, preserving both the mass and the maximum cost. [Assignments](../../formal/FiniteHeightGrids/Assignments.lean) uses strict convexity and single-row exchanges to identify the row contributions at a contact. [Fill](../../formal/FiniteHeightGrids/Fill.lean) treats missing entries.
- [Closed](../../formal/FiniteHeightGrids/Closed.lean) proves closure of the factorizations with free zeros. In place of the paper's cycle argument, restrict to entries positive in the limit. Their logarithms lie in the closed range of a linear map into a finite-dimensional space.
- [Encode](../../formal/FiniteHeightGrids/Encode.lean) and [Recover](../../formal/FiniteHeightGrids/Recover.lean) relate finite models with arbitrarily many rows to a compact matrix space. [Attainment](../../formal/FiniteHeightGrids/Attainment.lean) obtains the normalized maximum, and [Ratio](../../formal/FiniteHeightGrids/Ratio.lean) passes between normalized cost and probability mass. [SharedMax](../../formal/FiniteHeightGrids/SharedMax.lean) covers the common alphabet.

The source accepts finite nonempty row spaces with positive row masses and no empty rows. The paper gives the reduction from a general measure space by grouping identical patterns and discarding empty rows. That reduction and the approximation and rate theorems (Theorems 2 and 3) are outside the Lean proof.

With Lean and mathlib v4.29.0 and the library target registered, run at the repository root

~~~sh
export LEAN_NUM_THREADS=1
lake build FiniteHeightGrids
lake env lean -j1 -t0 -DwarningAsError=true papers/finite-height-grids/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/finite-height-grids/Audit.lean
~~~
