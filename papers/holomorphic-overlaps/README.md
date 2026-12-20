<!-- 254 geometry -->
# Exact overlaps for holomorphic iterated function systems

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/HolomorphicOverlaps.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Consider finitely many univalent holomorphic maps taking a plane domain compactly into itself with no common fixed point. For positive Bernoulli weights, combine the masses of all spellings giving the same map and let h be their entropy rate. Write χ for the mean derivative loss.

- If one periodic multiplier is nonreal, the stationary measure has dimension min(2, h/χ).
- For an invariant relatively closed regular real-analytic curve the cap is one, even if the curve has several components.
- In either case the set dimension is the capped ordinary pressure zero when there are no exact overlaps. Section 8 gives a nonlinear example of dimension strictly between one and two, with distinct products as close as prescribed at every sufficiently large length.

The measure formulas allow arbitrary exact relations. For the classification of the remaining systems see [Real multipliers and changes of word order](../real-multipliers/). Simultaneous homotheties whose attractor spans the plane can require projection terms. The proof uses [the real analytic comparison method](../analytic-overlaps/) and the information estimates of [Distinct products on the line](../distinct-pressure/). The test in Section 2 uses finitely many prefixes and two neighboring powers of a linearized word.

## Verification

The dimension theorems are proved in the paper. Lean verifies part of the comparison construction in Section 5, using [AnalyticOverlaps](../../formal/AnalyticOverlaps.lean).

- `Chart` specifies the univalent maps in a linearizing coordinate, a word with a nonreal multiplier, a letter moving zero and a nonaffine letter. `Profiles` records the normalized slopes and differences on an open neighborhood. These are inputs.
- [PlaneProfiles](../../formal/HolomorphicOverlaps/PlaneProfiles.lean) and [PlaneMotion](../../formal/HolomorphicOverlaps/PlaneMotion.lean) handle the passage to motions. `Chart.quadratics` obtains arbitrary complex quadratic fields by real linear combinations and limits.
- [PlaneFlow](../../formal/HolomorphicOverlaps/PlaneFlow.lean) gives the flow realization. For a supplied compact family of trajectories, `Stage.read_flow` produces arbitrarily accurate comparison words for all sufficiently large common lengths. It checks every intermediate step of both the forward and reverse readings.

The profile hypotheses from close products, the choice of trajectories, the four-disk geometry, and the entropy and dimension arguments remain paper proofs.

~~~sh
lake build HolomorphicOverlaps
lake env lean -j1 -t0 -DwarningAsError=true papers/holomorphic-overlaps/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/holomorphic-overlaps/Audit.lean
lake env leanchecker -v HolomorphicOverlaps
lake env leanchecker --fresh -v HolomorphicOverlaps
~~~
