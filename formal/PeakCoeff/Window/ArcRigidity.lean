import PeakCoeff.Window.ArcTransitions

/-! Rigidity on the closed calibrated arc, or its reflection. The
possible preperiodic endpoint is removed by equality of measures of a
set and its preimage. Distances then expand exactly almost surely. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Set MeasureTheory Filter

structure Orientation (s : ℕ) (ρ : ℝ → ℝ) : Prop where
  abs_eq : ∀ x, |ρ x|=|x|
  continuous : Continuous ρ
  step : ∀ x, Follows s (ρ x) (ρ (PeakDigits.circleMap s x))

theorem left_orientation (s : ℕ) : Orientation s id :=
  ⟨fun _ => rfl,continuous_id,follows s⟩

theorem right_orientation (s : ℕ) : Orientation s (fun z => -z) :=
  ⟨abs_neg,continuous_id.neg,fun z => (follows s z).reflect⟩

variable {s : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
  (h : MeasurePreserving (PeakDigits.circleMap s) μ μ)
include h

omit [IsProbabilityMeasure μ] in
theorem same_integral {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x,f (PeakDigits.circleMap s x) ∂μ) = ∫ x,f x ∂μ := by
  have he := integral_map (μ:=μ) h.measurable.aemeasurable hf.aestronglyMeasurable
  rwa [h.map_eq,eq_comm] at he

theorem deviation_integrable : Integrable (deviation s) μ := by
  apply (integrable_const (π+contact s)).mono' (by unfold deviation; fun_prop)
  filter_upwards [circle_support h] with x hx
  rw [Real.norm_eq_abs,deviation,abs_abs]
  have ha := contact_pos s
  exact abs_le.mpr ⟨by linarith [pi_pos,abs_nonneg x],by linarith⟩

variable (hs : 3≤s)
include hs

theorem no_entry : ∀ᵐ x ∂μ, |PeakDigits.circleMap s x|=contact s → |x|=contact s := by
  let D := {x : ℝ | |x|=contact s}
  have hm : MeasurableSet D := measurableSet_eq_fun measurable_id.abs measurable_const
  have hi : D ⊆ PeakDigits.circleMap s ⁻¹' D := by
    intro x hx
    change |PeakDigits.circleMap s x|=contact s
    rw [circle_flip hs hx,abs_neg]
    exact hx
  have he := ae_eq_of_subset_of_measure_ge hi (h.measure_preimage hm.nullMeasurableSet).le
    hm.nullMeasurableSet (measure_lt_top _ _).ne
  filter_upwards [he] with x hx
  exact fun hu => Eq.mpr hx hu

theorem arc_rigidity {ρ : ℝ → ℝ} (ho : Orientation s ρ)
    (ha : ∀ᵐ x ∂μ, ρ x∈arc s) : μ=alternating s := by
  have ha' := h.quasiMeasurePreserving.ae ha
  have hsign : ∀ᵐ x ∂μ, ρ x ≤ -contact s ∨ 0 < ρ x := by
    filter_upwards [ha,ha'] with x hx hy
    exact arc_sign hs hx hy (ho.step x)
  have he : (fun x => deviation s (PeakDigits.circleMap s x)) =ᵐ[μ]
      fun x => (s:ℝ)*deviation s x := by
    filter_upwards [ha,ha',h.quasiMeasurePreserving.ae hsign,no_entry h hs] with x hx hy hz hk
    have hh := expands hs hx hy (ho.step x) hz
      (by rw [ho.abs_eq,ho.abs_eq]; exact hk)
    simpa only [deviation,ho.abs_eq] using hh
  have hh := integral_congr_ae he
  rw [same_integral h (by unfold deviation; fun_prop),integral_const_mul] at hh
  have hz : (∫ x,deviation s x ∂μ)=0 := by
    by_contra hne
    have ht : (s:ℝ)=1 := (mul_right_cancel₀ hne (hh.symm.trans (one_mul _).symm))
    exact (large hs).ne ht.symm
  have he' := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun _ => abs_nonneg _)) (deviation_integrable h)).1 hz
  apply alternating_unique hs h
  filter_upwards [he'] with x hx
  exact deviation_zero.mp hx

end PeakWindow
