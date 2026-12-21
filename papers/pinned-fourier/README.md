<!-- 324 geometry -->
# Maximal Fourier decay for planar pinned distances

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/PinnedFourier.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Symbolic checks](../../tools/check_pinned_fourier.py)

Let the planar source and the pin law be boundedly supported measures satisfying ball bounds with exponents $s>1$ and $t>0$, where $s+t>2$. For $D_z(x)=|x-z|$, the average over $z$ of the largest Fourier coefficient on a dyadic annulus of the image under $(D_z,D_z^2)$ decays by a power of the radius. The source may be complex with total variation dominated by the given source bound. A second estimate treats $(D_z^p-1)/p$ simultaneously on compact ranges of $p$, with $\log D_z$ at zero. The supports may meet.

For each fixed source a single exceptional set of pins has Hausdorff dimension at most $2-s$. At $s+t=2$ the examples in Section 13 have two fixed laws with resonance on a common sequence at every pin in the support. One example violates any prescribed rate tending to zero. A second rules out every power rate while the local dimensions converge uniformly on both supports. The positive theorem concerns Fourier decay. Absolute continuity of the full distance law requires a different estimate.

## Verification

The Lean library has 21 modules and a root file. The names below are in `PinnedFourier.Records`.

- `Tree.fourScore_sum` controls a four-direction sum over a tree. `Tree.survivors_count` and `Tree.record_spec` give the retained leaves and a choice of at most three heavy tags per record, with every eligible transverse tag light. `Tree.inverse_sum` and `Tree.tagged_tube` bound the number of survivors in a tube.
- `Grid.inverse_bound`, `normalNet_volume`, `sphere_cover` and `Grid.prune` prove the inverse count and the selection of approximate normals. `Segment.projected` and `Segment.centres` turn derivative and endpoint bounds on actual line segments into a bound on the span of the projected child centres. `Grid.spread_of_segments` supplies this geometric condition for the chart.
- `Step.Chart.next_four`, `Chain.iterate_bound`, `Chain.terminal_four` and `Chain.geometric_cost` assemble the eight-position count from the supplied mass classes, chart data and terminal mass bound.

The formal results cover finite counting and the stated geometric steps of Sections 6 and 10. The construction of the analytic charts, differentiation of the phases, estimates for oscillatory integrals, global choice of scales, Fourier conclusions and resonance examples are paper proofs. The SymPy script checks the algebra of the jet and root variations and the squares of 18 first variations for collinear examples in Section 11. The uniform argument over all powers is in the paper.

From the repository root, using the pinned Lean toolchain and Python with SymPy, run

~~~sh
python3 -B tools/check_pinned_fourier.py
lake build PinnedFourier
lake env lean -t0 -DwarningAsError=true papers/pinned-fourier/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/pinned-fourier/Audit.lean
lake env leanchecker -v PinnedFourier
lake env leanchecker -v --fresh PinnedFourier
~~~
