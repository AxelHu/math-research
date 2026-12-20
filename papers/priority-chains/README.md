<!-- 212 analysis -->
# Priority chains and sharp stability for indicator tests

Preprint #212 by AxelHu, with Codex. [Paper](paper.pdf) · [TeX](paper.tex) · [Integer proof](../../tools/check_priority_chains.cpp) · [Independent checks](../../tools/check_priority_chains.py)

For two through five equally weighted measurable indicators at order two, the optimal mixture-to-assignment ratio is globally maximized at equal costs. The maxima are approximately 1.171572875254, 1.281881784200, 1.363306166079 and 1.427889396185. Theorem 1 gives the exact constants and all extremizing nonempty membership masses.

Write $z_i=h_i^{1/4}$ for the fourth roots of the positive heights (reciprocal costs), sorted in descending order, and $t_i=z_{i+1}/z_i$. The uniform comparison is

$$
n K_n(h)\le G_n-\max\left\{
a_n \sum_i(1-t_i)^2,\quad
\frac{G_n-n}{n-1}\sum_i\frac{(1-t_i)^2}{1+t_i}
\right\}.
$$

The coefficient of the second sum is best possible for the actual ratio. The first bound is stronger near equal costs. This does not settle the best coefficient for the different square-root penalty used in [preprint #210](../three-indicators/).

## Verification

The paper proves a recursion with arbitrary rates and an exact criterion for equality for every finite number of labels. The closed-cube part of the argument uses a C++20 program with signed 128-bit integer support. It treats both equality corners separately and checks all closed children of each unresolved box.

Run the following from the repository root with Python 3.10+ and GCC on a 64-bit system. The command for five labels took about 25 minutes on one CPU in the recorded run.

~~~sh
set -eu
python3 -B tools/check_priority_chains.py --cpp
build=$(mktemp -d)
for n in 2 3 4 5; do
  g++ -std=c++20 -O3 -Wall -Wextra -Werror -fno-strict-overflow \
    -DCLOCK_LABELS="$n" tools/check_priority_chains.cpp -o "$build/cover$n"
  "$build/cover$n"
done
~~~

Each executable must end with PASS. The number of visited boxes is 47, 453, 8833 and 194577, respectively. The terminal counts are 24, 340, 7729 and 182416. The Python program uses exact fractions and integer square roots, checks the equal-height formulas, and compares the branch and barycentric calculations to C++ enclosures at twenty points. It also verifies the obstruction to reusing the square-root rates for four labels.

## Lean

[Entry](../../formal/PriorityChains.lean) · [Modules](../../formal/PriorityChains/) · [Independent statements](Statement.lean) · [Axiom audit](Audit.lean)

The modules use Lean and mathlib v4.29.0, with the finite-label extension of preprint #210 available as `ThreeIndicators.HigherPriority`. The imports reuse its measurable model, the convention for the available sets and the set of costs of disjoint assignments. The new proof uses no exponential-clock or integral approximation hypothesis.

| Result | Lean declarations in `PriorityChains` |
|---|---|
| Measurable split, budget and first-choice replacement | `mass_split`, `charges.after`, `charges.of_after`, `recursive_budget` |
| Proposition 2 and both directions of equality | `measurable_bound`, `gap_eq`, `exact_iff`, `ratio_eq_iff` |
| Equal-height recursion and prescribed masses at each step | `bound_uniform`, `exact_uniform`, `uniform_iff` |
| Signed product rule and the two identities before normalization | `chain_product`, `increment_pair`, `increment_long`, `kernel_long` |
| Unscaled chain recursion at the three-quarter rates | `paths_eq`, `path_bound` |
| Probability models for the baseline and exclusion of all larger triangular coefficients | `baseline`, `triangular_sharp` |

The last theorem proves necessity of the coefficient bound for any number of labels. Sufficiency for two through five uses the closed-cube proof. The explicit binomial inversion, normalized chain evaluation, arithmetic of the table, and integer interval program have not been formalized in Lean.

Run from the repository root.

~~~sh
export LEAN_NUM_THREADS=1
lake build PriorityChains
lake env lean -j1 -t0 -DwarningAsError=true papers/priority-chains/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/priority-chains/Audit.lean
~~~

Rebuild the PDF with TeX Live.

~~~sh
cd papers/priority-chains
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error paper.tex; done
~~~
