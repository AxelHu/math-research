<!-- 216 analysis -->
# Truncated entropy and the number of test heights

Preprint #216 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/TruncatedEntropy.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Numerical checks](../../tools/check_truncated_entropy.py) · [Reference output](expected.txt)

## Results

Fix $q>1$ and put $u=1/q$, $\beta=1-u$, $p=1/\beta$ and $G=\Gamma(u)$. For a finite or countable family of nonnegative tests on a probability space put

$$
J=\int\Big(\sum_i\lambda_i U_i\Big)^\beta\,d\mu,\qquad
D=\sup_{(E_i)}\sum_i\Big(\int_{E_i}U_i^\beta\,d\mu\Big)^q ,
$$

where the measurable sets $E_i$ are pairwise disjoint. Let $K_m$ be the supremum of $(J/D^u)^p$ over probability spaces and models with $0<D<\infty$ and at most $m$ distinct positive heights per test. Zero is free.

For weights $\lambda_i>0$ summing to one set

$$
H=\sum_i\lambda_i\log(1/\lambda_i),\qquad
A_r=\sum_i\lambda_i\min\big(\log(1/\lambda_i),r\big).
$$

Theorem 1 gives, uniformly over all such vectors of finite entropy and integers $m\ge1$,

$$
G^p K_m=H+\log(1+A_{m^2})+O_q(1).
$$

The same bounds hold when all tests must share a single set of at most $m$ positive heights. The lower estimate uses finite probability spaces. The cost is one for a single positive weight. With infinite entropy the costs are unbounded even over finite models of unit-height indicators.

Corollary 5 compares either convention with the unrestricted cost. Along any sequence with finite $H\to\infty$ the additive loss stays bounded exactly when $\liminf A_{m^2}/H>0$. Uniform weights on $n$ labels have threshold $\sqrt{\log n}$. If one label carries mass $1-1/\sqrt{\log n}$ and $n$ others split the remainder equally, the threshold is of order $H$.

The constants in Theorem 1 are explicit and depend only on $q$. The estimate leaves a bounded remainder. Strict loss for finite budgets at each nontrivial vector of finite entropy is covered by preprint #220. Preprint #226 gives order $m^{-4}$ for the loss at a fixed finite vector with at least two positive entries. Those finer statements are cited separately.

## Lean coverage

### The upper estimate

The module `TruncatedEntropy` verifies the profile construction and the integral bound in Section 2 of preprint #216. It works with a finite type of labels, positive weights $w_i$ summing to one, and sets $D_i$ of at most $m$ real logarithmic heights. An empty set is allowed. Each row has its own active set $S$ and selects a log height $a_i\in D_i$ for each $i\in S$. In this file $D_i$ denotes a height set. The quantity $d$ in the last theorem stands for the assignment root $D^u$ of the paper.

For $q>1$ write $u=1/q$, $p=1/(1-u)$ and let $Y$ have the gamma law with shape $u$ and rate one. Put $z=\log\sum_{i\in S}w_i e^{a_i}$ for any row with positive sum. The first example in `Statement.lean` expands the conclusions of `upper_certificate`. A single explicit family $f_i$ of uniformly bounded, nonnegative Borel functions satisfies

$
\sum_{i\in S}w_i e^{a_i-z}\,\mathbb E f_i(z-a_i-\log Y)\ge 1
$

on every such row. The price integrals exist separately for each label, and

$
\sum_i w_i\int_{\mathbb R}e^{-w_i e^{-v}} f_i(v)^p\,dv
\le H+\log(1+A_{m^2})+C_+.
$

Here $H=\sum_i w_i(-\log w_i)$ and $A_{m^2}=\sum_i w_i\min(-\log w_i,m^2)$. The functions `edgeFactor` and `recoveryFactor` are the paper's $\alpha$ and $\rho$, and `constant` gives exactly $1+\log 2+p(1+\alpha+\rho)^{p-1}(2\alpha/u+\rho(1+1/u))$. The certificate works more generally for any $0<u\le1$ and $p\ge1$ independent of one another.

The second example applies `upper_from_race`. Given $J\ge0$ and $d>0$, this theorem takes the exponential-race inequality $\Gamma(u)J\le d\,\mathrm{price}(f)^{1-u}$ for families satisfying `Covers` and `FinitePrice` as a hypothesis. It deduces

$
\Gamma(u)^p(J/d)^p\le H+\log(1+A_{m^2})+C_+.
$

`FinitePrice` requires integrability of each summand before the real-valued price is used. Lean assigns zero to the real integral of a nonintegrable function, so a hypothesis ranging over every bounded cover without this restriction would be too strong.

| Paper step | Lean declarations |
| --- | --- |
| Distinct differences, kernel translation and the omitted share | `difference_count`, `response_shift`, `omitted_le_response` |
| Compensation after shifting and summing over all retained labels | `retained_average`, `row_compensation` |
| Logarithm of the actual gamma law, positive moments and left tail | `shiftLaw`, `shift_probability`, `shift_moments`, `shift_tail` |
| Whole-line kernel integral and restricted integral estimates | `kernel_mass`, `peak_mass`, `response_mass`, `base_mass`, `surcharge_bounds` |
| Power increment, separate price bounds and truncation before averaging | `power_increment`, `label_cost`, `weighted_min`, `weighted_surcharge`, `total_cost_le` |
| Unconditional certificate and the final consequence of the race | `upper_certificate`, `upper_from_race` |

### The finite alphabet and lower estimate

[TruncatedEntropy.Lower](../../formal/TruncatedEntropy/Lower.lean) proves the following steps.

* `common_alphabet` realizes all the needed differences on one set of at most $m$ integer marks. `encode_pair` gives the exponential heights and the compensating row rescaling. `budget_compare` bounds the loss from the integer cutoff uniformly, including small $m$.
* `conditional_row` controls the conditional mixture from its mean and variance. `leader_payment` proves the pointwise comparison used in the assignment estimate.
* `finite_lower` combines the two root estimates and the cutoff comparison. The lower bound applies even if the available lower estimate on $J$ is negative. `prefix_limits` proves convergence of the two mass-weighted quantities for normalized finite prefixes.

The paper supplies the exponential race in Lemma 2, construction of the random table, the estimates for the roots used in `finite_lower`, and the passage from bounds for individual models to the two suprema. The countable extension and infinite-entropy conclusion use additional arguments in the text.

## Verification

From the repository root, using the pinned Lean toolchain, run

~~~sh
lake build TruncatedEntropy
lake env lean -j1 -DwarningAsError=true papers/truncated-entropy/Statement.lean
lake env lean -j1 -DwarningAsError=true papers/truncated-entropy/Audit.lean
lake env leanchecker -v TruncatedEntropy
~~~

From the paper directory, use Python 3.11 or later with the standard library and a TeX installation with pdfLaTeX.

~~~bash
python3 -B ../../tools/check_truncated_entropy.py > check216.out
cmp expected.txt check216.out
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The script and reference output come from the independent check of the two source notes. The script enumerates all 707,264 positive integer differences for the marks with $1\le d\le128$. The remaining checks use 70-digit decimal arithmetic. They include 765 rows of the exponential race, a family with a rare tail, conditional moments at 29 grid phases for each of 12 parameter choices, and 72 integrals with varying cutoffs. The last check exhibits failure of the periodic bound in Section 5 if the endpoint allowance is dropped.

These are deterministic diagnostics. The proof for arbitrary parameters is in the paper.
