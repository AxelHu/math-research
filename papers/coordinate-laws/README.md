<!-- 165 geometry -->
# All orders and all coordinate projections of a self-similar law

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/CoordinateLaws.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Finite checks](../../tools/check_coordinate_tables.py)

Fix a source dimension $0<s<d$ and a finite nonempty list of signed coordinate permutations. Consider affinely spanning, strongly separated systems with $N$ equiprobable letters, common ratio $N^{-1/s}$ and all the prescribed rotations, allowing repetitions. Theorem 1.1 describes the pointwise closure of the Rényi dimensions of **all** coordinate projections, simultaneously at every order from zero to infinity. It also gives uniform approximation after weighting by $(1-q)/(1+q)$. This continues the study of [images of self-similar measures](../orbit-images/).

One compact invariant family of almost entropic vectors, with a distinguished fixed point of total entropy $s$, represents the whole array. At order one use the distinguished point. Each other order is a maximum of linear functionals after weighting. Section 6 gives finite tests for one additional order when the Shannon vector is fixed. In the planar example with a prescribed quarter turn and source dimension one, both axes have limiting dimension $1$ below order one, $3/4$ at one and $0$ above one.

Section 4 asks how much of a weighted logarithmic moment of a marginal can be recovered by selecting an arbitrary nonempty subtable and computing Shannon entropies. For at most $M$ indexed rows, the worst loss over all tables and orders is
$\log\log M-\log\log\log M-1+o(1)$.
The loss is zero at orders $0,1,\infty$.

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
