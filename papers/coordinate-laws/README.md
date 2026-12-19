<!-- 165 geometry -->
# All orders and all coordinate projections of a self-similar law

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/CoordinateLaws.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Finite checks](../../tools/check_coordinate_tables.py)

Fix a source dimension $0<s<d$ and a finite nonempty list of signed coordinate permutations. Consider affinely spanning, strongly separated systems with $N$ equiprobable letters, common ratio $N^{-1/s}$ and all the prescribed rotations, allowing repetitions. Theorem 1.1 describes the pointwise closure of the Rényi dimensions of **all** coordinate projections, simultaneously at every order from zero to infinity. It also gives uniform approximation after weighting by $(1-q)/(1+q)$. This continues the study of [images of self-similar measures](../orbit-images/).

One compact invariant family of almost entropic vectors, with a distinguished fixed point of total entropy $s$, represents the whole array. At order one use the distinguished point. Each other order is a maximum of linear functionals after weighting. Section 6 gives finite tests for one additional order when the Shannon vector is fixed. In the planar example with a prescribed quarter turn and source dimension one, both axes have limiting dimension $1$ below order one, $3/4$ at one and $0$ above one.

Section 4 asks how much of a weighted logarithmic moment of a marginal can be recovered by selecting an arbitrary nonempty subtable and computing Shannon entropies. For at most $M$ indexed rows, the worst loss over all tables and orders is
$\log\log M-\log\log\log M-1+o(1)$.
The loss is zero at orders $0,1,\infty$.

## Supplements on finite subtables

[Optimal subtables](optimal-subtables.pdf) ([TeX](optimal-subtables.tex))
computes the best row selection for one marginal, the constants in the
large-table limit and the worst order. For an order of the form
$q=1+u/\log M$, the limiting maximal loss is $\tfrac12\log V(|u|)$.
The last section evaluates $V$ in three ranges, with transitions at
$1.570753\ldots$ and $1.982995\ldots$. A near maximizer has a prescribed
distribution of log multiplicities under row sampling. The sharp stability
exponent is one in the open middle range and one half outside it,
including the transition points. [Numerical checks](../../tools/check_subtable_regimes.py)
recompute the integrals directly from the lower envelope.

[The sharp number of active orders](active-orders.pdf)
([TeX](active-orders.tex)) counts positive orders at which two maximizing
lines of distinct slopes meet. With at most $M$ rows the maximum is
$K M+O(1)$, where $K=0.636343768709886\ldots$. Four distinct symbols
suffice for the lower bound. The [rational interval calculation](../../tools/check_active_constants.py)
bounds the constants with an explicit series remainder.

The finite optimization and the bound by the number of rows are checked
in Lean below. The sharp asymptotic count, limits and stability estimates
are paper proofs. Run the first two auxiliary checks from the repository root
with Python 3 and assertions enabled.

~~~sh
python3 tools/check_active_constants.py
python3 tools/check_subtable_regimes.py
~~~

[Stability](stability.pdf) ([TeX](stability.tex)) proves that a bounded
deficit forces exactly four symbols for all large totals, and pins each
of their counts to within a bounded error. Among tables with a different
number of symbols, the best ones eventually have five symbols, one
occurring once. [Numerical diagnostics](../../tools/check_stability.py)
illustrate the estimates. The asymptotic statements are proved in the
supplement.

[Eight rounded tables](eight-tables.pdf) ([TeX](eight-tables.tex))
uses fractional parts of the first three limiting proportions to
construct eight candidates. For sufficiently large totals $T$, at least
one attains the maximum at total exactly $T$, and that maximum belongs to
$\lfloor KT+3.15\rfloor+\{0,1,2\}$. Each candidate requires at most
27 comparisons of exact real secant slopes. The [rational checks](../../tools/check_eight_linear.py)
verify the turning constants and the linear inequalities behind the
fourteen branches and three translations.

[Direct localization](direct-localization.pdf) ([TeX](direct-localization.tex))
obtains the rounding bound from linear errors that depend on the
displacement. All maximizing integer offsets, including ties, lie in
a box of size 100. The [localization check](../../tools/check_localization.py)
uses rational arithmetic. No explicit starting total or finite-precision
rule for near ties is asserted.

Run these three additional scripts with Python 3 and assertions enabled.

~~~sh
python3 -B tools/check_stability.py
python3 -B tools/check_eight_linear.py
python3 -B tools/check_localization.py
~~~

## Verification

The [Lean library](../../formal/CoordinateLaws/) proves the finite extraction upper bounds used in Sections 3 and 4. All names below are in `CoordinateLaws`.

- `extract` and `extract_infinity` give the estimates for multiplicity vectors. `row_extraction` and `row_infinity` select actual subsets of rows, allowing bounded multiplicity in the full column. `rowError_vanish` handles the normalized error.
- `moment_abel` and `extract_threshold` bound the cost by $\log(1+q\log M)/(1+q)$ at finite orders. `threshold_zero` and `threshold_one` give exact recovery. `realize_counts` and `sharp_row_extraction` pass to actual rows, with the additional term $\log J$ for full-column multiplicity bounded by $J$.
- `optimal_order` identifies an attained maximum of this explicit upper bound. The matching lower constructions, the sharp asymptotic of the worst table, the geometric realization and the joint closure theorems remain manuscript proofs.

### Exact finite extraction for one marginal

For positive integer multiplicities $c_i$ of one fixed marginal, a nonempty subtable has counts $0\le d_i\le c_i$. At each finite order $q\ge0$, every optimal count vector has one of the following forms.

- If $0\le q\le1$, it is a common truncation $d_i=\min(c_i,k)$.
- If $q>1$, it keeps exactly the fibres with $c_i\ge k$, at full multiplicity. Fibres of equal size are treated together.

In both cases $1\le k\le\max_i c_i$. Write $m=\sum_i d_i\log d_i/\sum_i d_i$ with $0\log0=0$. The proof compares the separate gains $n(1+(q-1)(\log n-m))$ on $0\le n\le c_i$. Changing a single count while preserving or increasing its gain strictly improves the score, by $\log x<x-1$ for $x\ne1$. Thus each optimal count must uniquely maximize its gain. Distinct optimal tables can still tie.

The declarations below are in `CoordinateLaws.Optimal`.

- `optimal_shape`, `optimal_cap` and `optimal_prefix` give the necessary forms. `finite_maximum` finds an attaining threshold. `exact_loss` gives the exact loss $\log((\sum_i c_i^q)/A_q)/(1+q)$, where $A_q$ is the largest $\exp(\log\sum_i d_i+(q-1)m)$.
- `exact_rows` realizes a maximizing row subset when full labels have multiplicity at most one. With multiplicity at most $J$, `optimal_rows` bounds the additional loss by $q\log J/(1+q)$. This concerns one marginal at a time. The row subset may depend on the marginal and on $q$.

### Worst order for a fixed table

For each candidate $d$, its unnormalized log score is the line $Q_q(d)=H(d)+q\,m_d$ with $m_d$ the mean log multiplicity. The upper envelope of these lines determines the optimal score. Within the same `CoordinateLaws.Optimal` namespace:

- `worst_order` proves attainment of the maximum extraction loss over $0\le q<\infty$ at zero or at a crossing of two maximizing lines of distinct slopes. At infinity the loss is zero by `CoordinateLaws.extract_infinity`.
- `vertices_le_rows` bounds the number of these active crossings together with zero by the number of rows. This counts the orders to test after finding the upper envelope.
- For unequal positive multiplicities, `every_worst_order` proves that every maximizing order is a positive active crossing, differs from one, and has strictly positive loss. The order and both maximizing count vectors are for the same marginal.

For a candidate $d$ maximizing at $q$ with loss $L$, the function
$\sum_i\exp(t\log c_i-Q_t(d)-(1+t)L)$
equals one at $t=q$. A tangent line picks an endpoint of the interval on which $d$ is optimal, with loss at least $L$. A positive tangent slope guarantees the right endpoint is finite. The proof uses finite sums and includes the last unbounded interval.

~~~sh
lake build CoordinateLaws
lake env lean papers/coordinate-laws/Statement.lean
lake env lean papers/coordinate-laws/Audit.lean
~~~

The Python 3 check uses only the standard library. It enumerates all multiplicity partitions up to fourteen rows and their possible subtable counts, checks a three-coordinate family of extensions and writes a numerical `quarter-turn.tsv` in the working directory. Run it from a fresh output directory to keep the source tree clean.

~~~sh
tool="$PWD/tools/check_coordinate_tables.py"
(cd "$(mktemp -d)" && python3 -B "$tool")
~~~

### Active caps and finite stability bounds

The new statements use `CoordinateLaws.Optimal`.

- `leadsBelow_iff` characterizes the integer caps that uniquely maximize over **all** feasible count vectors on a nonempty open interval in $0<q<1$. With $S=\log T_d$ and $H$ the entropy, every right secant $(H(k)-H(j))/(S(j)-S(k))$ must be positive and greater than every left secant. This includes the two endpoints and excludes isolated ties.
- `GapFit` records a strict uniform error bound for a normalized family of secant differences. Under that bound, `GapFit.last_test` reduces all right comparisons to the last one for $\varepsilon\le 1/6$. The failed positions form an initial segment measured from the right endpoint for $\varepsilon\le 1/3$. Their number lies between the two perturbed ceiling penalties when the interval contains the lower penalty. `GapFit.nine_tests` reduces the filter to nine positions if $d+\varepsilon\le7$ and $L\ge9$.
- `tail_surcharge` bounds the entropy cost of each extra positive integer count. `stability_budget` and `four_rigidity` deduce an explicit deviation bound and exclusion of both extra counts and zero padding from the quantitative stability inequality and a lower bound on the attained count.

The finite secant criterion is unconditional for positive input counts. The stability inequality, the analytic estimate giving `GapFit` and the global reduction to eight rounded tables are separate inputs or manuscript results.

### Discrete stationarity for an optimal cap

`cap_stationary_window` proves a discrete estimate at every optimal cap $1\le k<\max_i c_i$ and every $0\le q<1$, including ties. Write $f(k)=\log k-m_k$ using the mean log count of the capped table. Then
\[
  \left|\frac{q}{1-q}-f(k)\right|<\frac1k,\qquad
  \left|q-\frac{f(k)}{1+f(k)}\right|<\frac1k .
\]
Apply the strict one-coordinate gain test at $k-1$ and $k+1$ in a fibre longer than $k$. For the upper bound use $(k+1)\log(1+1/k)\le1+1/k$. For the lower bound use $(k-1)\log(k/(k-1))\ge1-1/k$ for $k>1$, with the zero product handled separately. `cap_one_advantage` evaluates the score difference from cap one exactly at the stationary order. If it is at most $-\log(k)/k$ and $k>1$, `cap_one_exclusion` rules out the cap on the entire interval below one. These estimates require no continuous monotonicity assumption.

### Counting leading lines and testing rounded tables

`count_active` and `count_caps_upper` count the original set of active orders including zero. For positive input counts the number equals the number of distinct vectors uniquely optimal at some positive order. This is the number of leading caps below one plus the number of proper upper prefixes leading above one. No general position hypothesis is needed, even at multiple ties.

`four_height_count` proves the formula for the actual set of active orders using nine comparisons at each of the three upper gap endpoints. Its hypotheses are `regularGap` on each gap and `orderedPrefixes` on the four upper level sets. The former asks for a bounded tail of at least ten positions with a normalized secant error bound, strictly increasing record unit secants before that tail, and separation from later secants. The latter asks for ordered slopes and adjacent crossing orders. The proof propagates strict support backwards and handles endpoint caps, integer reversals, and weak comparisons at ties.

The namespace `CoordinateLaws.Optimal.Rounding` contains the direct rational rounding proof. `binary_lower` certifies fourteen linear branches on the full closed unit cube. `move_inside` proves that three integer translations suffice for a nonbinary competitor satisfying the relaxed inequalities. The proofs use rational constants and do not import a computed certificate. `eight_reduction` combines these statements with integer scores and upper and lower bounds on the actual penalties. `finite_rounding` first localizes the competitor from explicit weighted and inverse estimates, then proves attainment among the eight binary choices and membership in the three-integer window.

The uniform analytic estimates giving the hypotheses for large totals, the four-symbol stability inequality and the transcendental bounds on the limiting constants remain external to these Lean results. No numerical threshold for sufficiently large totals is asserted.

### Direct localization

`Rounding.direct_rounding` starts with an unrestricted integer competitor, the binary estimates, the affine score identity and the three row bounds with error $10^{-5}+10^{-7}(|x|+|y|+|z|)$. Linear arithmetic first gives a bound on the displacements themselves. This removes the need for external inverse or weight estimates in the rounding step. Every maximizing offset, including ties, lies in the hundred-element product $[-1,2]\times[-1,3]\times[-2,2]$ over the integers. The eight binary choices still attain the value. `Rounding.candidateBox_card` gives the exact cardinality. Obtaining the initial error estimates uniformly for sufficiently large totals remains an analytic step.
