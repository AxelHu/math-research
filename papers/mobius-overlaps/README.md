<!-- 262 geometry -->
# Exact overlaps and dimension for conformal systems in higher dimensions

[Paper](paper.pdf) · [Main source](paper.tex) · [Measures](measure.tex) · [Free products](code.tex) · [Restrictions and low orders](extension.tex) · [Lean library](../../formal/MobiusOverlaps.lean) · [Statements](Statement.lean)

See [Chapter 6](https://hexagonmath.org/pdf/2612.06322v1#page=156) of the [unified monograph](../../monographs/exact-overlaps/README.md) for higher-dimensional conformal systems.

Revision 2, December 2026. Consider finitely many conformal injections of a domain in Euclidean dimension at least three, each taking the domain compactly inside itself. Either orientation is allowed. All exact relations between products are permitted.

## Which maps to count

If there is no common fixed point on the compactified space, restrict the maps to the smallest generalized sphere containing the attractor. A completed affine plane is allowed. Two restrictions coincide precisely when the maps agree on the attractor. Write k for the dimension of the sphere.

- The dimension of the projected measure is the entropy rate of the exact restrictions divided by the mean derivative loss, capped at k. This holds for independent positive weights and for stationary sources with positive letter masses when the independent product of the past and future marginals is absolutely continuous with respect to the actual law.
- Hausdorff, packing and both box dimensions of the attractor are the zero of the distinct-restriction pressure capped at k. The free code used in the proof works for all lengths simultaneously, with logarithmic extra length.
- For orders between zero and one, the finite product optimizations converge to the common value of the stationary and ergodic optimizations. The paper gives a weighted pressure formula. This part uses uniform block approximation of spelling costs, which allows some nonstationary references. Absolute continuity at a cut alone is not the hypothesis here.

Counting full maps gives the same rates in codimensions one and two. In four dimensions the paper constructs a system with a one-dimensional invariant axis, four choices in the full space and two choices on the attractor at each step. The difference persists after capping at one. The paper also gives a three-dimensional example explaining why fixed linear subspaces alone are insufficient.

An interior common fixed point gives a singleton. At a common exterior fixed point the maps become similarities in a common coordinate. Section 7 uses invariant quotients on the affine span for Bernoulli measures and a prefix code formula for the attractor and low orders. Its proof uses the similarity result in [Exact overlaps and full slices](https://hexagonmath.org/pdf/2612.02957v1).

Related papers include [holomorphic products](../holomorphic-overlaps/), [dependent letters](../dependent-overlaps/) and [low orders](../holomorphic-spectra/).

## Verification

The [Lean development](../../formal/MobiusOverlaps/) has three parts.

* [Cuts](../../formal/MobiusOverlaps/Splice.lean) and [information transfer](../../formal/MobiusOverlaps/InformationTransfer.lean) start with a stationary law on two-sided sequences. They treat a bounded number of moving cuts, a common probability kernel, finite reports and arbitrary measurable observations tested by finite partitions. The library proves ergodicity of powers, grouping into blocks, equivalence with the independent cut law and [positivity of conditional word probabilities](../../formal/MobiusOverlaps/ConditionalPositive.lean) given the entire exterior. [Simultaneous tests](../../formal/MobiusOverlaps/ManyTests.lean) use a specified deterministic continuation at each prefix.
* In one or two normal directions the library proves the finite count from the orthogonal action, assuming that restriction and normal action together determine a full product. [Refinement estimates](../../formal/MobiusOverlaps/Cost.lean) bound entropy and weighted sums, and the rate statements allow subexponential fibre sizes.
* In the codimension-three example the library proves the map counts and exact entropies, invariance and uniqueness of the compact attractor, Euclidean derivative weights, [pressure root gaps](../../formal/MobiusOverlaps/RootGap.lean) and [grid upper bounds for Borel probabilities](../../formal/MobiusOverlaps/MeasureGap.lean). The entropy quotient comparison takes the specified bounds on the mean contraction loss as input. The grid estimates do not require the dimension formulas of this manuscript.

The later [conformal proof](../cut-overlaps/Conformal.lean) in the [unified monograph](../../monographs/exact-overlaps/#conformal-systems) starts from the original maps and proves the measure, set and low-order formulas in Theorems 1.4.1–1.4.4. Its [proof guide](../cut-overlaps/Coverage.md#products-on-the-smallest-sphere) traces the derivative comparisons, the all-length free code and the reduction to a smaller sphere. To check those results use the [CutOverlaps verification commands](../cut-overlaps/README.md#verification). The commands below check the original preprint library. Its information comparison uses natural logarithms. The change of units does not affect a sublinear bound.

From the repository root run

~~~sh
lake build MobiusOverlaps
lake env lean -j1 -t0 -DwarningAsError=true papers/mobius-overlaps/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/mobius-overlaps/Audit.lean
lake env leanchecker -v MobiusOverlaps
lake env leanchecker --fresh -v MobiusOverlaps
python3 papers/mobius-overlaps/checks/verify-extension.py
~~~

The last command uses SymPy for the small matrix ranks and finite checks on the example. Compile `paper.tex` with pdfLaTeX in this directory, keeping the four source files together.
