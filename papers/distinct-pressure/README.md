<!-- 246 geometry -->
# Distinct products and the dimension of real analytic attractors

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/DistinctPressure.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

See [Chapter 4](https://hexagonmath.org/pdf/2612.06322v1#page=100) of the [unified monograph](../../monographs/exact-overlaps/README.md) for the pressure formula for real analytic attractors.

**Full set formula in Lean.** The later [AttractorCheck.interval](../cut-overlaps/Attractors.lean) proves the interval pressure formula starting from the maps. See the [main proof](../../formal/CutOverlaps/HistoryRealAttractor.lean) and the [guide](../cut-overlaps/Coverage.md). The scope described below refers to the earlier library of this preprint.

Let finitely many real analytic contractions of an interval have nonvanishing derivatives and no common fixed point. At each length, sum the powers of the derivative norms of the distinct product maps, counting each map once. The zero of the resulting pressure, capped at one, gives the Hausdorff, packing and box dimensions of the attractor. Exact relations and arbitrarily close distinct products are both allowed.

The paper builds on the comparison maps and measure theorem of [Exact overlaps for real analytic contractions on the line](../analytic-overlaps/). For the affine branch it uses [Guarded words and low-order dimensions of self-similar measures](https://github.com/AxelHu/entropy-and-tensors/tree/718c7450b1c71325da75f55ed386fa8d35541c4d/papers/guarded-words/).

[Addendum on four-disk graphs and short guards](README-short-blocks.md) · [Finite checks](../../tools/check_short_blocks.py)

## Verification

The proof of the full theorem is in the paper. The Lean library verifies the following parts. The statements and audit expose the inputs retained in each part.

- The pressure is defined using sets of distinct restricted maps. [DefectDimension](../../formal/DistinctPressure/DefectDimension.lean) proves the unique zero and the unconditional Hausdorff upper bound. [DefectLimit](../../formal/DistinctPressure/DefectLimit.lean) also gives packing and both box dimensions and an ordinary limit of covering quotients under the stated packet hypotheses.
- [WalkCore](../../formal/DistinctPressure/WalkCore.lean) and [WalkChoice](../../formal/DistinctPressure/WalkChoice.lean) handle pruning the finite multigraph, including loops, and the possible nonbacktracking transitions. These are the combinatorial inputs at the start of Section 2.
- [CollisionSum](../../formal/DistinctPressure/CollisionSum.lean) proves the collision estimate for arbitrary laws by a finite weighted sum, covers mismatches by neighboring active guards, and bounds the cumulative entropy cost on refinements. The probabilistic input is the fixed-set bound and the forced activity of at least one neighbor at each mismatch.
- [DirectGeometry](../../formal/DistinctPressure/DirectGeometry.lean) proves simultaneous recognition by finitely many derivatives for all permutations of the chosen word frames. The hypotheses include a linearizing coordinate, nonprojectivity in that coordinate, analytic chart and inverse data, and uniform convergence of the normalized words and their first derivatives to analytic charts. The operator action, stationary family and convergence of the polynomial frames are derived. [DirectLinearization](../../formal/DistinctPressure/DirectLinearization.lean) derives injectivity and excludes a common nonzero invariant space of finite dimension, using the two-monomial criterion of [DirectBranch](../../formal/DistinctPressure/DirectBranch.lean). The random infinite words carry the product law.
- [PacketShift](../../formal/DistinctPressure/PacketShift.lean), [PacketAverage](../../formal/DistinctPressure/PacketAverage.lean) and [PacketRate](../../formal/DistinctPressure/PacketRate.lean) prove ordinary convergence of grid entropy per level from the fixed-prefix comparison and the information limits at fixed prefix length. The finite shift can exceed the averaging horizon. A linear grid bound on the attractor then gives the information inequality for each packet.
- [FromGuards](../../formal/DistinctPressure/FromGuards.lean) connects the row estimates to the pressure conclusion on the actual interval. It uses the connected partitions of the finite support, a discrete sum over logarithmic precisions, selection of a short entropy gap and descent of the information deficit per marked position.

The endpoint in [PacketRate](../../formal/DistinctPressure/PacketRate.lean) combines the guarded branch with the fixed-prefix bounds, as well as a separate single-read alternative. It yields the unique pressure root, four dimensions and the limit as the covering radius tends to zero, subject to the hypotheses in `Profile.Inputs`.

The proofs of the analytic graph obstruction, the local decoding and information tests, the construction supplying the packet hypotheses and the projective selection argument remain in the paper. This is a partial formalization.
