<!-- 254 geometry -->
# Exact overlaps for holomorphic iterated function systems

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/HolomorphicOverlaps.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Consider finitely many univalent holomorphic maps taking a plane domain compactly into itself with no common fixed point. For positive Bernoulli weights, combine the masses of all spellings giving the same map and let h be their entropy rate. Write χ for the mean derivative loss.

- If one periodic multiplier is nonreal, the stationary measure has dimension min(2, h/χ).
- For an invariant relatively closed regular real-analytic curve the cap is one, even if the curve has several components.
- In either case the set dimension is the capped ordinary pressure zero when there are no exact overlaps. Section 8 gives a nonlinear example of dimension strictly between one and two, with distinct products as close as prescribed at every sufficiently large length.

The measure formulas allow arbitrary exact relations. For the classification of the remaining systems see [Real multipliers and changes of word order](../real-multipliers/). Simultaneous homotheties whose attractor spans the plane can require projection terms. The proof uses [the real analytic comparison method](../analytic-overlaps/) and the information estimates of [Distinct products on the line](../distinct-pressure/). The test in Section 2 uses finitely many prefixes and two neighboring powers of a linearized word.

## Comparison words and finite returns

Revision 2 replaces the two short loops in Section 6 by interpolation at separated points. A smallest sufficiently dense induced subgraph has no adjacent vertices of degree two. Consequently every arrival has a choice of two predecessor labels within at most two backward steps. The resulting displacement estimate has constants independent of the size of the graph.

The [Lean library](../../formal/HolomorphicOverlaps.lean) now starts with the original system on a bounded domain, a univalent extension to a neighborhood of its closure and the stated nonreal, nonaffine and close-product hypotheses. It uses [AnalyticOverlaps](../../formal/AnalyticOverlaps.lean) and the graph arguments of [DistinctPressure](../../formal/DistinctPressure.lean).

- [PlaneExtension](../../formal/HolomorphicOverlaps/PlaneExtension.lean) defines the domain assumptions. The proof constructs the linearizing coordinate, normalized profiles and the four disks needed for comparisons. [PlaneMotion](../../formal/HolomorphicOverlaps/PlaneMotion.lean) constructs the quadratic velocities. [PlaneFlow](../../formal/HolomorphicOverlaps/PlaneFlow.lean) checks the intermediate steps of the comparisons and their reverses.
- [PlaneDense](../../formal/HolomorphicOverlaps/PlaneDense.lean), [PlaneInterpolate](../../formal/HolomorphicOverlaps/PlaneInterpolate.lean) and [PlaneReach](../../formal/HolomorphicOverlaps/PlaneReach.lean) treat branching, interpolation and continuation. The obstruction applies to a finite family of actual states.
- [PlaneSystemLaw](../../formal/HolomorphicOverlaps/PlaneSystemLaw.lean) gives `DomainSystem.returns_of_failure` and `DomainSystem.returns_of_gap`. Their conclusion [ReturnFamily](../../formal/HolomorphicOverlaps/PlaneFamilies.lean) bounds the probability of success by an exponential in minus the number of marked steps. The constants work over all finite histories for a given sufficiently long coding and a positive lower bound on symbol probabilities.

The return estimate requires the cuts, finite transitions with the specified independence and recovery properties, endpoint labels and the state identities. At a marked step it requires the within-class bounds on the domain, near-identity control and a displacement witness on the compact test set. The paper constructs these histories from the random words. The entropy argument across scales and the dimension theorems are paper proofs.

## Verification

~~~sh
lake build HolomorphicOverlaps
lake env lean -j1 -t0 -DwarningAsError=true papers/holomorphic-overlaps/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/holomorphic-overlaps/Audit.lean
lake env leanchecker -v HolomorphicOverlaps
lake env leanchecker --fresh -v HolomorphicOverlaps
~~~
