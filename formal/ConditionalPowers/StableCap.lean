import ConditionalPowers.BallCover
import ConditionalPowers.TransverseMoment

/-! Fixed-factor robustness of the tail small-ball condition under
the bounded phase perturbation in the local band argument. -/
noncomputable section
namespace ConditionalPowers.StableCap

open MeasureTheory Metric Set BallCover TransverseMoment
open scoped ENNReal NNReal
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- An a.e. displacement by at most δ requires only enlargement by δ
of the observed ball. No injectivity or density of either law is
needed. -/
theorem map_closedBall_enlarge (μ : Measure X) (P Q : X → V)
    (hP : Measurable P) (hQ : Measurable Q)
    {δ : ℝ} (h : ∀ᵐ x ∂μ, dist (Q x) (P x) ≤ δ) (z : V) (r : ℝ) :
    μ.map Q (closedBall z r) ≤ μ.map P (closedBall z (r+δ)) := by
  rw [Measure.map_apply hQ isClosed_closedBall.measurableSet,
    Measure.map_apply hP isClosed_closedBall.measurableSet]
  apply measure_mono_ae
  refine h.mono fun x hx hQx => ?_
  change dist (Q x) z≤r at hQx
  change dist (P x) z≤r+δ
  have ht := dist_triangle (P x) (Q x) z
  rw [dist_comm (P x) (Q x)] at ht
  linarith

/-- Original and perturbed caps at the same physical scale,
with only the fixed packing constant depending on the displacement. -/
theorem map_unit_scale_stable (μ : Measure X) (P Q : X → V)
    (hP : Measurable P) (hQ : Measurable Q)
    {M : ℝ} (hM : 0<M) (C : ℝ≥0) (A : ℝ≥0∞)
    (hD : ∀ᵐ x ∂μ, dist (Q x) (P x)≤(C:ℝ)/M)
    (hA : ∀ z, μ.map P (closedBall z M⁻¹)≤A) (z : V) :
    μ.map Q (closedBall z M⁻¹) ≤
      ENNReal.ofReal ((1+2*(1+(C:ℝ)))^Module.finrank ℝ V)*A := by
  have h := map_closedBall_enlarge μ P Q hP hQ hD z M⁻¹
  have hb : M⁻¹+(C:ℝ)/M=(1+(C:ℝ))/M := by rw [← one_div M,add_div]
  rw [hb] at h
  exact h.trans (by simpa only [NNReal.coe_add,NNReal.coe_one] using
    enlarge_physical_cap (μ.map P) hM (1+C) A hA z)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The displacement hypothesis is automatic for a linear perturbation
by U/M on source vectors of uniformly bounded norm. -/
theorem bounded_linear_perturbation (μ : Measure X) (x : X → V) (P : V → V)
    (U : V →L[ℝ] V) {R M : ℝ} (hM : 0<M) (hR : ∀ᵐ s ∂μ, ‖x s‖≤R) :
    ∀ᵐ s ∂μ, dist (P (x s)+M⁻¹ • U (x s)) (P (x s)) ≤ ‖U‖*R/M := by
  filter_upwards [hR] with s hs
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg (inv_nonneg.mpr hM.le)]
  refine (mul_le_mul_of_nonneg_left ((U.le_opNorm (x s)).trans
    (mul_le_mul_of_nonneg_left hs (norm_nonneg U))) (inv_nonneg.mpr hM.le)).trans_eq ?_
  rw [div_eq_mul_inv,mul_comm]

end ConditionalPowers.StableCap
