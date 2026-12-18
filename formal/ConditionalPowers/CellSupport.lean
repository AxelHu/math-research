import ConditionalPowers.FiniteCellBand

/-! A stopped cell's concrete mass and support bounds. Translation
errors add at the I/M cell center; the tiny perturbation of the
tail is not treated as a separate white-noise approximation. -/
noncomputable section
namespace ConditionalPowers.CellSupport
open Set Metric MeasureTheory StoppedCellPhase DyadicEnergy
open scoped ENNReal
variable {F V I X : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology F] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace X]

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology F] in
theorem point_cell_support (P U : F→L[ℝ] V) (b v : F) (I₀ : V)
    {M R C D E : ℝ} (hM : 1≤M) (hR : ‖M • P b-I₀‖≤R)
    (hC : ‖U b‖≤C) (hD : ‖P v‖≤D) (hE : ‖U v‖≤E) :
    dist ((P+M⁻¹ • U) (b+M⁻¹ • v)) (M⁻¹ • I₀)≤(R+C+D+E)/M := by
  have hM' : 0<M := by linarith
  have hi : 0≤M⁻¹ := inv_nonneg.mpr hM'.le
  have hi1 : M⁻¹≤1 := (inv_le_one₀ hM').mpr hM
  have he : (P+M⁻¹ • U) (b+M⁻¹ • v) - M⁻¹ • I₀ =
      M⁻¹ • (M • P b-I₀+U b+P v+M⁻¹ • U v) := by
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,map_add,map_smul,smul_add,
      smul_sub,smul_smul,inv_mul_cancel₀ hM'.ne',one_smul]
    abel
  rw [dist_eq_norm,he,norm_smul_of_nonneg hi,div_eq_mul_inv,mul_comm _ M⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ hi
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hR hC)) hD)) ?_)
  rw [norm_smul_of_nonneg hi]
  exact (mul_le_of_le_one_left (norm_nonneg _) hi1).trans hE

theorem atomic_cell_mass (p : I→ℝ) (hp : ∀ i,0≤p i) (hp1 : ∑ i,p i≤1)
    (τ : Measure X) [IsFiniteMeasure τ] (hτ : τ univ≤1)
    (b : I→F) (v : I→X→F) (hv : Measurable (Function.uncurry v))
    (P U : F→L[ℝ] V) (M : ℝ) :
    cellLaw (atomic (fun i=>ENNReal.ofReal (p i)) id) τ b v P U M univ ≤ 1 := by
  let κ := atomic (fun i=>ENNReal.ofReal (p i)) (id : I→I)
  have hκ : κ univ≤1 := by
    dsimp only [κ,atomic,id_eq]
    simp only [Measure.finset_sum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1
  letI : IsFiniteMeasure κ := ⟨hκ.trans_lt ENNReal.one_lt_top⟩
  have hb : Measurable b := measurable_of_finite b
  have f : Measurable (fun z : I×X => (P+M⁻¹ • U) (b z.1+M⁻¹ • v z.1 z.2)) :=
    (P+M⁻¹ • U).continuous.measurable.comp
      ((hb.comp measurable_fst).add (measurable_const.smul hv))
  change Measure.map _ _ univ≤1
  rw [Measure.map_apply f MeasurableSet.univ,preimage_univ,← Set.univ_prod_univ,Measure.prod_prod]
  exact mul_le_one' hκ hτ

theorem actual_cell_support (p : I→ℝ) (hp : ∀ i,0≤p i) (hp1 : ∑ i,p i≤1)
    (τ : Measure X) [IsFiniteMeasure τ] (hτ : τ univ≤1)
    (b : I→F) (v : I→X→F) (hv : Measurable (Function.uncurry v))
    (P U : F→L[ℝ] V) (I₀ : V) {M R C D E : ℝ} (hM : 1≤M)
    (hR : ∀ i, ‖M • P (b i)-I₀‖≤R) (hC : ∀ i, ‖U (b i)‖≤C)
    (hD : ∀ i x, ‖P (v i x)‖≤D) (hE : ∀ i x, ‖U (v i x)‖≤E) :
    let μ := cellLaw (atomic (fun i=>ENNReal.ofReal (p i)) id) τ b v P U M
    μ univ≤1 ∧ ∀ᵐ y ∂μ, dist y (M⁻¹ • I₀)≤(R+C+D+E)/M := by
  dsimp only
  refine ⟨atomic_cell_mass p hp hp1 τ hτ b v hv P U M,?_⟩
  have hb : Measurable b := measurable_of_finite b
  have f : Measurable (fun z : I×X => (P+M⁻¹ • U) (b z.1+M⁻¹ • v z.1 z.2)) :=
    (P+M⁻¹ • U).continuous.measurable.comp
      ((hb.comp measurable_fst).add (measurable_const.smul hv))
  unfold cellLaw
  have hs : MeasurableSet {y : V | dist y (M⁻¹ • I₀)≤(R+C+D+E)/M} :=
    measurableSet_le (continuous_id.dist continuous_const).measurable measurable_const
  exact (ae_map_iff f.aemeasurable hs).mpr <| Filter.Eventually.of_forall fun z =>
    point_cell_support P U (b z.1) (v z.1 z.2) I₀ hM (hR z.1) (hC z.1) (hD z.1 z.2) (hE z.1 z.2)

end ConditionalPowers.CellSupport
