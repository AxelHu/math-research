<!-- 159 geometry -->
# Visibility from every point and moving rows of analytic maps

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ObservedBands.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $\mu$ be a finite-system self-similar probability of dimension $s>d-1$ in $\mathbb R^d$, $d\ge 2$. Its direction distribution from **each** center has a density with respect to surface measure, continuous in the center in the $L^1$ norm. The conditional laws on rays have exact dimension $s-d+1$ almost everywhere for that distribution. For sets, visible surface area is bounded below uniformly on bounded sets of centers. There is no restriction on overlaps or rotations.

The general analytic image theorem assumes strict dimension inequalities on invariant subspaces and excludes a nonzero common row subspace invariant under the connected commutator subgroup. It gives absolute continuity, the conditional dimension, and total variation continuity under local $C^{k+2}$ perturbations for target rank $k$. A singular parameter measure is enough in the averaged band estimate. The paper uses the [dimension formula](../orbit-images), [stopping and conditional estimates](../rotation-bands), [uniform cap and rotation estimates](../tangent-bands), and [Banaji and Yu's sparse spectrum theorem](https://arxiv.org/abs/2606.09743).

## Verification

The [statement file](Statement.lean) lists the checked claims. The [audit](Audit.lean) inspects all 54 modules of `ObservedBands`, including the entry point. Their direct library dependencies are [TangentBands](../../formal/TangentBands.lean) and [PeakFlat](../../formal/PeakFlat.lean).

- The [chart](../../formal/ObservedBands/Chart.lean) calculations give the derivative, kernel, surjectivity and restriction properties. Lean also covers [weighted exceptional strips](../../formal/ObservedBands/Exceptional.lean), [averaging with correlated cosets](../../formal/ObservedBands/Frames.lean) and the [metric continuity argument](../../formal/ObservedBands/Variation.lean). The [visible-area reduction](../../formal/ObservedBands/Visibility.lean) uses the actual direction map. It assumes a compactly supported source law with no atoms at the centers in question, a density formula and continuity in $L^1$. It proves Borel measurability of the visible set after deleting the center and a uniform lower bound on its area for compact families of centers.
- In Section 2, [`Visible.sparse_iff`](../../formal/ObservedBands/Visible/Simultaneous.lean) proves that the unweighted sparse-spectrum property for a compactly supported probability is equivalent to one exceptional cover working simultaneously for every bounded Lipschitz weight. For a finite system of contracting similarities whose law spans a positive-dimensional ambient space, `Visible.self_similar_tests` derives this property from the [flattening theorem](../../formal/PeakFlat/Bridge/Flattening.lean) of [paper 161](../peak-flat/), including the case of vanishing Fourier limsup.
- For the exceptional-frequency step in Section 4, [`Visible.self_similar_bulk`](../../formal/ObservedBands/Visible/Bulk.lean) gives a uniform cell estimate for $0\le\gamma<3\delta$ under the stated mass, transverse strip and amplitude bounds.
- [`ShiftEnergy.pair_constant`](../../formal/ObservedBands/ShiftEnergy/Project.lean) bounds weighted Fourier energy on a ball by the volume scale times the projected close-pair mass. The [tail estimate](../../formal/ObservedBands/ShiftEnergy/Tail.lean) needs that mass at just one radius. The [finite-net argument](../../formal/ObservedBands/ShiftEnergy/Uniform.lean) controls the supremum and Lipschitz constant over a compact convex set of shifts from an energy estimate for all measurable weights of modulus at most one.
- [`ShiftEnergy.self_similar_affine_bulk`](../../formal/ObservedBands/ShiftEnergy/Bulk.lean) provides the estimate for one affine cell. [`ShiftEnergy.affine_integral`](../../formal/ObservedBands/ShiftEnergy/Integral.lean) proves joint integrability for measurable data and gives the iterated integral with the parameter on the outside. The input includes the prefix mass, the supplementary strip condition, a frequency range, a sampling measure dominated by volume on the frequency ball and the tail collision bound. Reflecting frequencies converts the positive exponential in Lean to the convention in the paper.

The induction that removes a moving row, the simultaneous selection of whole prefixes, the linearization and localization errors and the summation over cells remain manuscript arguments. The rotation walk, the band criterion and the deductions of absolute continuity and conditional dimension in Section 5 also require manuscript proofs. The two main theorems have only partial Lean coverage.

Run the following commands from the repository root.

```sh
lake build ObservedBands
lake env lean -t0 -DwarningAsError=true papers/observed-bands/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/observed-bands/Audit.lean
lake env leanchecker -v ObservedBands
lake env leanchecker --fresh -v ObservedBands
```
