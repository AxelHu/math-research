import MovingExceptions.AverageTubes
import ConditionalPowers.BandFiniteMixture

/-! Matrix parameters versus original parameters. The law of a perturbation
is the literal image of the parameter law; restriction and convolution
happen on different spaces. -/
noncomputable section
namespace MovingLinks
open MeasureTheory Metric Set MovingExceptions.Strips
open ConditionalPowers.LocalizedTail ConditionalPowers.BandFiniteMixture
  ConditionalPowers.BandDeletion
open scoped ENNReal
variable {E X : Type*} [MeasurableSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    [MeasurableSpace (X →L[ℝ] Target k)] [BorelSpace (X →L[ℝ] Target k)]

local instance completeKer (P : X →L[ℝ] Target k) : CompleteSpace P.ker := by
  letI : CompleteSpace X := FiniteDimensional.complete ℝ X
  exact P.isClosed_ker.isComplete.completeSpace_coe

def band (ρ : Measure X) (g : Target k → ℂ) (M : ℝ) (P : X →L[ℝ] Target k) : ℝ≥0∞ :=
  bandNorm (dilated g (M^2)) (ρ.map P)

theorem measurable_band (ρ : Measure X) [SFinite ρ] {g : Target k → ℂ}
    (hg : Measurable g) (M : ℝ) : Measurable (band ρ g M) := by
  have hd : Measurable (dilated g (M^2)) :=
    measurable_const.mul (hg.comp (measurable_const.smul measurable_id))
  exact band_norm_moving_map ρ _ hd (fun p : (X →L[ℝ] Target k) × X => p.1 p.2)
    (continuous_fst.clm_apply continuous_snd).measurable

theorem parameter_change (ρ : Measure X) [SFinite ρ] {g : Target k → ℂ}
    (hg : Measurable g) (M : ℝ) (hM : 0 < M) (μ : Measure E)
    (P : E → X →L[ℝ] Target k) (a₀ : E) (F : X ≃L[ℝ] X)
    (hp : Measurable (perturbation P a₀ F M)) :
    (∫⁻ a, band ρ g M (base P a F) ∂μ) =
    ∫⁻ U, band ρ g M (base P a₀ F + M⁻¹ • U) ∂μ.map (perturbation P a₀ F M) := by
  have hf : Measurable (fun U : X →L[ℝ] Target k => band ρ g M (base P a₀ F + M⁻¹ • U)) :=
    (measurable_band ρ hg M).comp (measurable_const.add (measurable_const.smul measurable_id))
  rw [lintegral_map hf hp]
  apply lintegral_congr
  intro a
  have he : base P a₀ F + M⁻¹ • perturbation P a₀ F M a = base P a F := by
    unfold perturbation
    rw [inv_smul_smul₀ hM.ne']
    ext x
    simp [base]
  rw [he]

omit [MeasurableSpace (X →L[ℝ] Target k)] [BorelSpace (X →L[ℝ] Target k)] in
theorem unconditional (ρ : Measure X) [IsProbabilityMeasure ρ] {g : Target k → ℂ}
    (hg : Measurable g) (M : ℝ) (hM : 0 < M) (μ : Measure E) (hμ : μ univ ≤ 1)
    (P : E → X →L[ℝ] Target k) :
    (∫⁻ a, band ρ g M (P a) ∂μ) ≤ ∫⁻ z, ‖g z‖ₑ := by
  have hd : Measurable (dilated g (M^2)) :=
    measurable_const.mul (hg.comp (measurable_const.smul measurable_id))
  have bound (a) : band ρ g M (P a) ≤ ∫⁻ z, ‖g z‖ₑ := by
    apply (smoothed_l1 _ hd _).trans
    rw [dilated_l1_eq g hg (by positivity), Measure.map_apply (P a).continuous.measurable
      MeasurableSet.univ, preimage_univ, measure_univ, mul_one]
  apply (lintegral_mono bound).trans
  rw [lintegral_const]
  exact mul_le_of_le_one_right' hμ

/-- The quantitative statement obtained from the physical band theorem. -/
def MatrixGain (ρ : Measure X) (g : Target k → ℂ) (Ω : Set (Target k))
    (O : Set (X →L[ℝ] Target k)) (R α c : ℝ) (H : ℝ≥0∞) : Prop :=
  ∀ P ∈ O, ∀ M : ℝ, 1 ≤ M → ∀ (σ : Measure (X →L[ℝ] Target k)) [IsFiniteMeasure σ],
    σ univ ≤ 1 → (∀ᵐ U ∂σ, ‖U‖ ≤ R) →
    (∀ θ ∈ Ω, ∀ y : X, σ.map (fun U => (P.ker.orthogonalProjection (U.adjoint θ) : X))
      (closedBall y M⁻¹) ≤ ENNReal.ofReal (M^(-α))) →
    (∫⁻ U, band ρ g M (P + M⁻¹ • U) ∂σ) ≤ H * ENNReal.ofReal (M^(-c))

omit [MeasurableSpace E] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (X →L[ℝ] Target k)] [BorelSpace (X →L[ℝ] Target k)]
    [FiniteDimensional ℝ X] in
theorem matrix_norm [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → X →L[ℝ] Target k) (a₀ a : E) (F : X ≃L[ℝ] X)
    (Q : E →L[ℝ] X →L[ℝ] Target k)
    {M B L J K : ℝ} (hM : 1 ≤ M) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (hsize : ‖a-a₀‖ ≤ B*M⁻¹) (hQ : ‖Q‖ ≤ J) (hF : ‖F.toContinuousLinearMap‖ ≤ K)
    (ht : ‖P a - P a₀ - Q (a-a₀)‖ ≤ L*‖a-a₀‖^2) :
    ‖perturbation P a₀ F M a‖ ≤ (L*B+J)*B*K := by
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hj := (norm_nonneg Q).trans hQ
  have hx := hsize.trans (mul_le_of_le_one_right hb (inv_le_one_of_one_le₀ hM))
  have h : ‖P a-P a₀‖ ≤ (L*B+J)*(B*M⁻¹) := by
    have hq := (Q.le_opNorm (a-a₀)).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
    calc
      _ ≤ ‖P a - P a₀ - Q (a-a₀)‖ + ‖Q (a-a₀)‖ := norm_le_norm_sub_add _ _
      _ ≤ L*‖a-a₀‖^2 + J*‖a-a₀‖ := add_le_add ht hq
      _ = (L*‖a-a₀‖+J)*‖a-a₀‖ := by ring
      _ ≤ _ := by gcongr
  unfold perturbation
  rw [norm_smul, Real.norm_of_nonneg hm.le]
  apply (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hm.le).trans
  have hk := (norm_nonneg F.toContinuousLinearMap).trans hF
  apply (mul_le_mul_of_nonneg_left (mul_le_mul h hF (norm_nonneg _) (by positivity)) hm.le).trans
  exact le_of_eq (by field_simp)

end MovingLinks
