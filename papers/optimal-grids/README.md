<!-- 240 probability -->
# Entropy deficits for related circle multipliers and optimal grids

AxelHu, with Codex · Preprint 240 · [Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/OptimalGrids.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a probability μ on the circle, H_r is the entropy in nats of the
r equal half-open arcs starting at zero. With integers 1 ≤ k ≤ r,
r ≥ 2, put R = r/k, t = log R and D = 1 − |μ̂(k)|. We study

```text
G = H_r(μ) − log k − t D,       I(t) = ∫₀¹ exp(t cos(2πx)) dx.
```

The [bounded remainder theorem](../bounded-remainder/paper.pdf)
bounds G for each fixed pair of independent multipliers. Here we let
the pair vary. The proofs in the paper are independent of that theorem.

## Results for all invariant probabilities

Assume invariance under multiplication by P ≥ 2 and Q = aP+1.

* **Theorem 1.** For a = 2, write h = P+1 and u = log h. The probability
  that hkx is farther than v > 0 from an integer is at most C D/v
  with an absolute C. As h grows, the supremum of G over all measures
  and all grids with R ≤ h is log I(u) + O(√u/h). Up to R ≤ A h u the
  upper bound is log I(u) + O_A(1). For R = o(h u) the upper bound is
  log I(u) + log 2 + o(1).
* **Theorem 2.** For a = 2, R tending to infinity and
  G = log I(t) + o(1), the centered and rescaled orbit has a common
  Gaussian limit with alternating signs. If R/h ≥ 1+δ for fixed δ > 0,
  then eventually R/h = 1+1/n exactly for an integer 1 ≤ n ≤ 1/δ.
  The paper gives this as a necessary condition and leaves
  realizability undecided.
* **Theorem 3.** For each fixed integer a ≥ 3 and sufficiently large t,
  G ≤ t − c_a √(t/log t), uniformly in P.

## Optimizing on division points

**Theorem 4** concerns mixtures of Haar probability and an arbitrary
law on the h-division points. It also holds on the subclass invariant
under reflection. The latter consists of the invariant mixtures for
P = h−1 and Q = 2h−1. In each class the theorem gives the second-order
asymptotic of the supremum over all k, r and weights. For large h every
maximizer has k = 1 and r = h−s, where
s ∼ (π/√2) √(log h / log log h). The theorem determines the optimizing
scale more precisely through an equation for π² log h / (2 s²).
The result does not give the unrestricted supremum over all invariant
probabilities at all resolutions.

**Proposition 6** certifies the unique maximizers in the symmetric
family for nine finite values of h. In particular the optimal s drops
from 3 at h = 23579 to 1 at h = 23581 and returns to 3 at h = 23585.
The [certificate](../../tools/check_division_constant.py) checks all
nine lower bounds in the gap column of the paper. Run it from the
repository root with Python 3.10 or later.

```sh
python3 -B -O tools/check_division_constant.py
```

The script uses integer endpoints on a grid of mesh 10⁻³⁶ and
outward rounding. Section 7 proves the reduction from unbounded k
and r to the tests in the script. The reported competing bound
`(0, 0)` means the enclosure of I(log h). A nonzero s with sign ±1
denotes a competing grid and real phase. The gap compares bounds on
exp(G) for different parameters. At fixed parameters, changes of
weights can have arbitrarily small cost.

[Addendum on sparse carries and local approximation](README-transport.md) · [Finite checks](../../tools/check_local_transport.py)

## Verification in Lean

[Statement.lean](Statement.lean) fixes five interfaces by their exact
types. The [library entry](../../formal/OptimalGrids.lean) imports
[the modules](../../formal/OptimalGrids). It reuses the finite
weighted entropy API from
[BoundedRemainder.Information](../../formal/BoundedRemainder/Information.lean)
and [BoundedRemainder.Coding](../../formal/BoundedRemainder/Coding.lean).

| Paper | Modules | Verified steps |
| --- | --- | --- |
| Section 3 | `Heat` | Finite permutation rows, two-step drift, dissipation and summation by parts. With zero initial data, the sum of squared second differences is at most 64 times the squared forcing norm. |
| Section 3 | `Splitting`, `Weak` | Mean replacement on disjoint sets, cancellation, the good part's squared norm and the exceptional-set bound. Given a squared operator bound of 64, selected sets at height v with averages at most 8v, the off-set cap v, enlargement factor A and kernel difference bound H, the weak type constant is A + 2048 + 4H. |
| Section 3 | `Phase`, `Concentration` | The exact phase defect and the recovery estimate for either center. A finite nonnegative weighted law satisfying the weak second-difference bound C D/v and the energy bound 3D has a chord-distance tail with constant C/2 + 21. |
| Sections 4 and 6 | `Alignment`, `Resonance` | The floor criterion for two points in one cell, disjoint pairs, the mass of separated boundary contacts, rational numerator constraint and exact label and boundary identities for aligned grids. |
| Section 5 | `Cone` | Equal carries imply diameter at most (2/a)ⁿ. On a weighted finite sample the grid entropy is bounded by the sum of the label costs and the log size of a supplementary code, given joint determination of the grid. |
| Sections 2 and 6 | `Gibbs` | Finite exponential comparison with an additive mean correction and the numerical implication giving the Haar weight bound 8/I. |

The lattice kernel estimates and selection of maximal rectangles,
passage to circle probabilities, construction and frequency estimates
of the carry code, limiting arguments and complete theorems remain
paper proofs. The rational certificates run separately from Lean.

## Reproduction

Use the repository's pinned toolchain. From its root run

```sh
lake build OptimalGrids
lake env lean -t0 -j1 -DwarningAsError=true papers/optimal-grids/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/optimal-grids/Audit.lean
```

[Audit.lean](Audit.lean) traverses declarations in all ten modules
including the library entry. It permits only `propext`,
`Classical.choice` and `Quot.sound` as axioms. After building, replay
the modules with the kernel checker.

```sh
set -- OptimalGrids
for file in formal/OptimalGrids/*.lean
do
  set -- "$@" "OptimalGrids.$(basename "$file" .lean)"
done
lake env leanchecker -v "$@"
```
