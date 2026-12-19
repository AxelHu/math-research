import ConditionalPowers.SharpNullSlope

/-! The ambient upper local dimension of every finite real measure.
The density comparison constant may depend on the centre. -/

noncomputable section
namespace ConditionalPowers.GPLineUpper

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open FibreMeasure SharpNullSlope

variable (σ : Measure ℝ) [IsFiniteMeasure σ]

theorem lower_mass : ∀ᵐ z ∂σ, ∃ c : ℝ, 0 < c ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, c*r ≤ σ.real (ball z r) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume σ,
    Measure.rnDeriv_lt_top volume σ] with z hz hf
  obtain ⟨C,hC,_⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hf
  have cp : 0 < (C : ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp (bot_le.trans_lt hC))
  refine ⟨(C : ℝ)⁻¹,inv_pos.mpr cp,?_⟩
  obtain ⟨δ,hδ,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hz.eventually_lt_const hC)
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hδ : Iio δ ∈ 𝓝 (0 : ℝ)).filter_mono nhdsWithin_le_nhds] with r hr hu
  have rp : 0 < r := hr
  have ru : r < δ := hu
  have hrat :
      volume (closedBall z (r/2)) / σ (closedBall z (r/2)) < (C : ℝ≥0∞) :=
    small (show r/2 ∈ Ioo 0 δ from ⟨half_pos rp,(half_lt_self rp).trans ru⟩)
  have h := (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.coe_ne_top)
    (Or.inl (measure_ne_top _ _))).mp hrat.le
  have hle := h.trans (mul_le_mul_right
    (measure_mono (closedBall_subset_ball (half_lt_self rp))) _)
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (measure_ne_top _ _)) hle
  rw [inv_mul_le_iff₀ cp]
  simpa only [ENNReal.toReal_mul,ENNReal.coe_toReal,← measureReal_def,
    Real.volume_real_closedBall (half_pos rp).le,show 2*(r/2)=r by ring] using he

theorem full (lb : Lower σ) : exactLocal σ 1 := by
  filter_upwards [lb,lower_mass σ] with z hl h
  obtain ⟨c,hc,hm⟩ := h
  refine tendsto_order.mpr ⟨hl,?_⟩
  intro b hb
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have lim := ht.rpow_const (.inr (sub_nonneg.mpr hb.le))
  rw [Real.zero_rpow (sub_pos.mpr hb).ne'] at lim
  filter_upwards [hm,lim.eventually_lt_const hc,self_mem_nhdsWithin,
    (gt_mem_nhds zero_lt_one : Iio (1 : ℝ) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds]
    with r mass small hp hu
  have rp : 0 < r := hp
  have ru : r < 1 := hu
  have hlt : r^b < σ.real (ball z r) := by
    have eq : r^b = r^(b-1) * r := by rw [← Real.rpow_add_one rp.ne',sub_add_cancel]
    rw [eq]
    exact (mul_lt_mul_of_pos_right small rp).trans_le mass
  rw [localSlope,div_lt_iff_of_neg (Real.log_neg rp ru)]
  have tt := Real.log_lt_log (Real.rpow_pos_of_pos rp _) hlt
  rwa [Real.log_rpow rp] at tt

end ConditionalPowers.GPLineUpper
