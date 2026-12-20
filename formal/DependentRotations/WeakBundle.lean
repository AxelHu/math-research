import DependentRotations.WeakInject

/-!
# Finite input to an unrestricted orbit

Summing norms rather than squares of norms only changes the polynomial
allowance. In particular no cardinality hypothesis on the quotient group
is used in these estimates.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory Finset

variable {I E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace G]
  {μ : Measure G} {d : G → G → ℝ} {L : ℝ}

theorem CenteredOrbit.additive {R : G → E ≃ₗᵢ[ℝ] E} (s : Finset I) (y : I → E)
    (hy : ∀ i ∈ s, CenteredOrbit μ (orbitAction R) d (y i) L) :
    CenteredOrbit μ (orbitAction R) d (∑ i ∈ s, y i) (s.card * L) := by
  have he (g : G) : orbitAction R g (∑ i ∈ s, y i) = ∑ i ∈ s, orbitAction R g (y i) := by
    simp only [orbitAction, map_sum]
  have hi := fun i h => (hy i h).integrable
  constructor
  · simp only [he]
    exact integrable_finset_sum s hi
  · simp only [he]
    rw [integral_finset_sum s hi]
    exact sum_eq_zero (fun i h => (hy i h).centered)
  · intro g h
    rw [he, he, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun i h' => (hy i h').displacement g h)).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_left_comm]

variable [DecidableEq I] [TopologicalSpace G] [BorelSpace G] [CompactSpace G]
  [IsProbabilityMeasure μ]

def bundle (μ : Measure G) [IsProbabilityMeasure μ] (s : Finset I) (F : I → C(G,ℝ)) :
    FiberSpace I μ := ∑ i ∈ s, onLabel μ i (centeredTest μ (F i))

theorem bundle_self {s : Finset I} (F : I → C(G,ℝ)) (i : I) (hi : i ∈ s) :
    bundle μ s F i = intoL2 μ (centeredTest μ (F i)) := by
  change FiberFlow.project μ i (bundle μ s F) = _
  rw [bundle, map_sum, sum_eq_single_of_mem i hi]
  · exact onLabel_self _ _
  · intro j _ hj
    exact onLabel_ne j i (Ne.symm hj) _

theorem bundle_bound (s : Finset I) {F : I → C(G,ℝ)} (hf : ∀ i ∈ s, ∀ g, ‖F i g‖ ≤ 1) :
    ‖bundle μ s F‖ ≤ s.card * (2:ℝ) := by
  unfold bundle
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, (2:ℝ) := sum_le_sum fun i hi =>
      (onLabel_bound _ _).trans (centeredTest_bound (hf i hi))
    _ = _ := by rw [sum_const, nsmul_eq_mul]

variable {K : Type*} [Group K] [Group I] [Group G] [ContinuousMul G] [MeasurableMul G]
  [μ.IsMulLeftInvariant] (c : CosetData K I μ d)

theorem CosetData.centered_bundle (hi : ∀ x g h, d (x*g) (x*h) = d g h)
    (s : Finset I) {F : I → C(G,ℝ)} (hf : ∀ i ∈ s, ∀ g h, ‖F i g - F i h‖ ≤ d g h * L) :
    CenteredOrbit μ (orbitAction c.right) d (bundle μ s F) (s.card * L) :=
  CenteredOrbit.additive s _ (fun i h => c.centered_onLabel hi i (hf i h))

end DependentRotations.Mixing
