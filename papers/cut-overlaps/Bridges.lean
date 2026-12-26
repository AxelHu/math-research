import CutOverlaps

/-!
# The two ends of a word and its rotation

Sections 2.6–2.8 of *Exact overlaps and dimension for stationary measures
and conformal attractors*. The actual path law is stationary. Its two
half-lines have joint law absolutely continuous with respect to their
independent product. Triviality of their common information is (T).
The alphabet may be countably infinite. Use its positive-probability
letters. No lower bound on word probabilities is assumed.

In the conditional law, the right end moves with the sample for the
almost sure assertions. For the integral the ends always live on the
same product probability space. Probe.Result states both conclusions
and identifies the finite measure by its sum over words. The normalized
version may be filled in arbitrarily at density zero.
-/

open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open CutOverlaps.History.Junction CutOverlaps.History.Junction.Rotor

namespace PassageCheck

-- Finite modifications and conditional affine span. The last three
-- statements here need no absolute continuity at the cut.
#check Editing.transfer
#check Span.haar
#check Span.conditional_span
#check Span.similarities

-- Tail of the group extension and the conditional expectation on it.
#check bridge_tail
#check tail_condExp

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] [IsIsometricSMul Kᵐᵒᵖ K]
    {U : A → K} {ν : Measure (N U)} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem two_ends (a : A) (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : μ.map (shift 1) = μ)
    (ac : halves μ ≪ (halves μ).fst.prod (halves μ).snd)
    (tr : CommonStates.Readout.Trivial (halves μ))
    (pos : ∀ i, μ {x | x 0 = i} ≠ 0)
    (gen : Dense (Subgroup.closure (range U) : Set K)) :
    letI : Nonempty A := ⟨a⟩
    Probe.Result (stationaryLaw stat ac tr) U a ν :=
  Probe.stationary a μ stat ac tr pos gen

#print Probe.Result
#print Probe.Version
#print posterior
#print weighted
#print TwoEnds

-- Apply these estimates to the finite_kernel field. The first and
-- last segments can be entire half-lines. The two path identities give
-- the positions of the segments and the order of the weighted products.
#check Gaps.kept_path
#check Gaps.weight_path
#check Gaps.uniform
#check TwoEnds.prescribed
#check TwoEnds.targets
#check Gaps.mixed
#check Signs.result
#check Signs.gap
#check Signs.impossible
#check Torus.result

-- Orthogonal letters. One joint law works in both directions, with and
-- without the exterior. See the two fields paths and blocks for the costs.
#check Whirl.stationary_rotations
#check Whirl.product
#check Whirl.closed
#print Whirl.Rotation
#print Whirl.Certificate
#print Whirl.Comparison
#check CutOverlaps.Dictionary.MetricCode.Covar.polynomial_speeds

end PassageCheck
