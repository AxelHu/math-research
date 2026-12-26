import CutOverlaps

/-!
# Similarities with a measurable cut

Theorems 1.3.2–1.3.4 of *Exact overlaps and dimension for stationary
measures and conformal attractors*. The law lives on two-sided paths.
At the cut `joint μ 0` makes the past and future independent with their
original marginals. The hypothesis in this file is absolute continuity
of the actual law with respect to this product.

The first proof below constructs all inputs from the similarities and
the measure. In the other proofs `g` packages the same five map fields
and `p` the same four law fields.
-/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps.History.Junction

namespace CompatibilityCheck

variable {A E : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Theorem 1.3.2. The conclusion includes the rate limits, minima,
statewise quotients and slices, and the invariant-plane case on the
whole attractor measure. -/
theorem compatible (b : A → E) (U : A → E ≃ₗᵢ[ℝ] E) (r : A → ℝ)
    (pos : ∀ a, 0 < r a) (small : ∀ a, r a < 1)
    (μ : Measure (Path A)) [prob : IsProbabilityMeasure μ]
    (erg : Ergodic (shift 1) μ) (ac : μ ≪ joint μ 0) :
    (SimInput.mk b U r pos small).system.Conclusion (Law.mk μ erg ac) :=
  SimInput.compatible _ _

variable (g : SimInput A E) (p : Law A)

/-- Theorem 1.3.3. All active states count, even if some have identical
quotient kernels. -/
theorem bounds (support : Cost.Full p) (span : Cost.Spans g)
    (fin : p.active.Finite) : Cost.Bounds p g.system :=
  g.finite_states support span fin

/-- Theorem 1.3.4. This version works directly with an eventual
strict upper bound, including when tails vanish identically. -/
theorem quarter (support : Cost.Full p) (span : Cost.Spans g)
    (connected : IsPreconnected (Cost.rotations g)) {c : ℝ} (hc : c < 1/4)
    (low : ∀ᶠ t in atTop, Touch.stat p t ≤ c) : Cost.Formula p g.system :=
  g.eventual_quarter support span connected hc low

end CompatibilityCheck

#print CutOverlaps.History.Junction.Similarities.Conclusion
#print Cost.Bounds
#print Cost.Formula
#print CutOverlaps.History.Tail.Series
#check SimInput.connected_states
#check Touch.moment
#check Touch.endpoint
#check Sharp.optimal
#check Sharp.bounded_examples
#check Sharp.common_sequence
#check SimInput.critical

#print axioms CompatibilityCheck.compatible
#print axioms CompatibilityCheck.bounds
#print axioms CompatibilityCheck.quarter
#print axioms Sharp.optimal
#print axioms Sharp.bounded_examples
#print axioms Sharp.common_sequence
#print axioms SimInput.critical
