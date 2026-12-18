import ConditionalPowers.ActualCoefficientDecay

/-! Exact phase decomposition of the actual (nonrenormalized) cell
law of a stopped prefix and an independent retained tail. -/
noncomputable section
namespace ConditionalPowers.StoppedCellPhase
open MeasureTheory GaussianPairs ObservedGaussian
open scoped RealInnerProductSpace

variable {E V Z X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace Z] [MeasurableSpace X]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem wave_add_right (w a b : V) : wave w (a+b)=wave w a*wave w b :=
  map_mul (char w) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem wave_smul_swap (w x : V) (M : ℝ) : wave (M • w) x=wave w (M • x) := by
  rw [wave,wave,real_inner_smul_left,real_inner_smul_right]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Algebraic decomposition before removing the common window
character. The positions in the retained tail still vary genuinely. -/
theorem scaled_cell_phase (P U : E→L[ℝ]V) (b v : E) (ξ : V) {M : ℝ} (hM : M≠0) :
    wave (M • ξ) ((P+M⁻¹ • U) (b+M⁻¹ • v)) =
      (wave ξ (M • P b)*wave ξ (U b))*wave ξ (P v+M⁻¹ • U v) := by
  rw [wave_smul_swap,← wave_add_right,← wave_add_right]
  congr 1
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,map_add,map_smul,smul_add,
    smul_smul,show M*M⁻¹=1 from mul_inv_cancel₀ hM,one_smul]
  rw [show M*(M⁻¹*M⁻¹)=M⁻¹ by field_simp]

/-- A cell's pushforward is an actual law on Euclidean observation
space, not a formal sum over an auxiliary grid. -/
def cellLaw (κ : Measure Z) (τ : Measure X) (b : Z→E) (v : Z→X→E)
    (P U : E→L[ℝ]V) (M : ℝ) : Measure V :=
  (κ.prod τ).map fun p => (P+M⁻¹ • U) (b p.1+M⁻¹ • v p.1 p.2)

omit [FiniteDimensional ℝ V] in
theorem actual_cell_transform [SecondCountableTopology E] (κ : Measure Z) [IsFiniteMeasure κ]
    (τ : Measure X) [IsFiniteMeasure τ] (b : Z→E) (v : Z→X→E)
    (hb : Measurable b) (hv : Measurable (Function.uncurry v))
    (P U : E→L[ℝ]V) (ξ : V) {M : ℝ} (hM : M≠0) :
    observedTransform (cellLaw κ τ b v P U M) id 1 (M • ξ) =
      ∫ u, (wave ξ (M • P (b u))*wave ξ (U (b u))) *
        observedTransform τ (fun x => P (v u x)+M⁻¹ • U (v u x)) 1 ξ ∂κ := by
  let S (p : Z×X) := (P+M⁻¹ • U) (b p.1+M⁻¹ • v p.1 p.2)
  have hS : Measurable S := (P+M⁻¹ • U).continuous.measurable.comp
    ((hb.comp measurable_fst).add (measurable_const.smul hv))
  have hξ : Measurable (wave (M • ξ) : V→ℂ) :=
    (show Continuous (wave (M • ξ) : V→ℂ) by unfold wave; fun_prop).measurable
  have hI : Integrable (fun p : Z×X => wave (M • ξ) (S p)) (κ.prod τ) :=
    Integrable.of_bound (hξ.comp hS).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => (wave_norm _ _).le)
  simp only [observedTransform,Pi.one_apply,id_eq,one_mul]
  change (∫ y, wave (M • ξ) y ∂(κ.prod τ).map S) = _
  rw [integral_map hS.aemeasurable hξ.aestronglyMeasurable,integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards with u
  calc
    _ = ∫ x, (wave ξ (M • P (b u))*wave ξ (U (b u))) *
        wave ξ (P (v u x)+M⁻¹ • U (v u x)) ∂τ := by
      apply integral_congr_ae
      filter_upwards with x
      exact scaled_cell_phase P U (b u) (v u x) ξ hM
    _ = _ := integral_const_mul (μ:=τ)
      (wave ξ (M • P (b u))*wave ξ (U (b u)))
      (fun x => wave ξ (P (v u x)+M⁻¹ • U (v u x)))

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
/-- Separation of the common window phase, the transverse character
and the bounded affine parameter amplitude, following the actual
coordinate splitting in the paper. -/
theorem window_phase_split (P U : E→L[ℝ] V) (T : E→L[ℝ] Y)
    (A : Y→L[ℝ] V) (B : V→L[ℝ] V) (hU : U = A.comp T+B.comp P)
    (ξ I : V) (b v : E) {M : ℝ} (hM : M≠0) :
    (wave ξ (M • P b)*wave ξ (U b))*wave ξ (P v+M⁻¹ • U v) =
      (wave ξ (M⁻¹ • B I)*wave ξ (A (T b))*wave ξ (M • P b)) *
        wave ξ ((P v+M⁻¹ • U v)+M⁻¹ • B (M • P b-I)) := by
  have hB : M⁻¹ • B I + M⁻¹ • B (M • P b-I) = B (P b) := by
    rw [map_sub,map_smul,smul_sub,smul_smul,inv_mul_cancel₀ hM,one_smul]
    abel
  have e : U b = A (T b) + (M⁻¹ • B I + M⁻¹ • B (M • P b-I)) := by
    rw [hB,hU]
    rfl
  conv_lhs => rw [e]
  simp only [wave_add_right]
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
theorem bounded_window_drift (P U : E→L[ℝ] V) (B : V→L[ℝ] V) (I : V) (b v : E)
    {M R C D K : ℝ} (hM : 0<M) (hR : ‖v‖≤R) (hU : ‖U‖≤C)
    (hB : ‖B‖≤D) (hK : ‖M • P b-I‖≤K) :
    ‖M⁻¹ • (U v+B (M • P b-I))‖≤(C*R+D*K)/M := by
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hM.le),div_eq_mul_inv,mul_comm _ M⁻¹]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM.le)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (U.le_opNorm v).trans (mul_le_mul hU hR (norm_nonneg _) ((norm_nonneg U).trans hU))
  · exact (B.le_opNorm _).trans (mul_le_mul hB hK (norm_nonneg _) ((norm_nonneg B).trans hB))

omit [FiniteDimensional ℝ V] in
/-- The actual stopped-cell transform after taking the common
parameter phase out of the prefix integral. No renormalization or
atomic tail replacement is made. -/
theorem actual_windowed_transform [SecondCountableTopology E]
    (κ : Measure Z) [IsFiniteMeasure κ] (τ : Measure X) [IsFiniteMeasure τ]
    (b : Z→E) (v : Z→X→E) (hb : Measurable b) (hv : Measurable (Function.uncurry v))
    (P U : E→L[ℝ] V) (T : E→L[ℝ] Y) (A : Y→L[ℝ] V) (B : V→L[ℝ] V)
    (hU : U=A.comp T+B.comp P) (ξ I : V) {M : ℝ} (hM : M≠0) :
    observedTransform (cellLaw κ τ b v P U M) id 1 (M • ξ) =
      wave ξ (M⁻¹ • B I) *
        ∫ u, (wave ξ (A (T (b u)))*wave ξ (M • P (b u))) *
          observedTransform τ
            (fun x => (P (v u x)+M⁻¹ • U (v u x)) + M⁻¹ • B (M • P (b u)-I)) 1 ξ ∂κ := by
  rw [actual_cell_transform κ τ b v hb hv P U ξ hM]
  simp only [observedTransform,Pi.one_apply,one_mul]
  let C := wave ξ (M⁻¹ • B I)
  let G (u : Z) := wave ξ (A (T (b u)))*wave ξ (M • P (b u))
  let H (u : Z) (x : X) := wave ξ ((P (v u x)+M⁻¹ • U (v u x))+M⁻¹ • B (M • P (b u)-I))
  calc
    _ = ∫ u, (C*G u)*(∫ x,H u x ∂τ) ∂κ := by
      apply integral_congr_ae
      filter_upwards with u
      calc
        _ = ∫ x, (wave ξ (M • P (b u))*wave ξ (U (b u))) *
            wave ξ (P (v u x)+M⁻¹ • U (v u x)) ∂τ :=
          (integral_const_mul (μ:=τ) (wave ξ (M • P (b u))*wave ξ (U (b u)))
            (fun x=>wave ξ (P (v u x)+M⁻¹ • U (v u x)))).symm
        _ = ∫ x,(C*G u)*H u x ∂τ := by
          apply integral_congr_ae
          filter_upwards with x
          simpa only [C,G,H,mul_assoc] using window_phase_split P U T A B hU ξ I (b u) (v u x) hM
        _ = _ := integral_const_mul (μ:=τ) (C*G u) (H u)
    _ = C * ∫ u, G u*(∫ x,H u x ∂τ) ∂κ := by
      simp_rw [mul_assoc]
      exact integral_const_mul C (fun u => G u*(∫ x,H u x ∂τ))

end ConditionalPowers.StoppedCellPhase
