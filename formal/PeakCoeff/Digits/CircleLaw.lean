import PeakCoeff.Digits.OptimalLimit

/-! The map in principal coordinates on the circle. Invariance under
this Borel representative automatically puts the measure on [-π,π]. -/

noncomputable section
namespace PeakDigits
open Real Set MeasureTheory Filter

def circleMap (s : ℕ) (x : ℝ) := principal (s*x+π)

theorem winding_measurable : Measurable winding := by
  have hm : Monotone (fun x : ℝ => round x) := by
    intro x y h
    change round x≤round y
    rw [round_eq,round_eq]
    exact Int.floor_mono (add_le_add_left h _)
  exact hm.measurable.comp (show Measurable (fun x : ℝ => x/(2*π)) by fun_prop)

theorem circle_measurable (s : ℕ) : Measurable (circleMap s) := by
  have hp : Measurable principal :=
    measurable_id.sub (((show Measurable (fun n : ℤ => (n:ℝ)) from
      measurable_of_countable _).comp winding_measurable).mul measurable_const)
  exact hp.comp (show Measurable (fun x : ℝ => s*x + π) by fun_prop)

theorem correction_measurable (s : ℕ) (δ : ℝ) : Measurable (correction s δ) := by
  unfold correction
  apply Measurable.ite (measurableSet_le measurable_const measurable_id)
  · unfold potential
    fun_prop
  · unfold potential
    fun_prop

theorem circle_jump (s : ℕ) (z : ℝ) : π≤|s*z - circleMap s z| := by
  let k := 2*winding (s*z+π)-1
  have hk : k≠0 := by unfold k; omega
  have h1 : (1:ℝ)≤|(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rw [show (s:ℝ)*z-circleMap s z = (k:ℝ)*π by
    unfold circleMap principal k
    push_cast
    ring,abs_mul,abs_of_pos pi_pos]
  exact le_mul_of_one_le_left pi_pos.le h1

theorem circle_flip {s : ℕ} (hs : 3≤s) {z : ℝ} (hz : |z|=contact s) : circleMap s z = -z := by
  simpa only [Nat.cast_one,one_mul] using flip_contact hs odd_one hz

variable {s : ℕ} {μ : Measure ℝ} (h : MeasurePreserving (circleMap s) μ μ)
include h

theorem circle_support : ∀ᵐ z ∂μ, |z|≤π := by
  have he : ∀ᵐ z ∂μ.map (circleMap s), |z|≤π :=
    (ae_map_iff h.measurable.aemeasurable
      (measurableSet_le measurable_id.abs measurable_const)).2
      (Eventually.of_forall fun x => principal_mem _)
  rwa [h.map_eq] at he

variable [IsProbabilityMeasure μ]

theorem correction_integrable (δ : ℝ) : Integrable (correction s δ) μ := by
  obtain ⟨C,_,hc⟩ := correction_bound s δ
  apply (integrable_const C).mono' (correction_measurable s δ).aestronglyMeasurable
  filter_upwards [circle_support h] with z hz
  rw [Real.norm_eq_abs]
  exact hc z hz

theorem cost_average (δ : ℝ) :
    Integrable (fun z => cost s δ z (circleMap s z)) μ ∧
    (∫ z,cost s δ z (circleMap s z) ∂μ) =
      cos (contact s)*cos δ - ∫ z,cos (z+δ) ∂μ := by
  have h0 : Integrable (fun z => cos (z+δ)) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    exact Eventually.of_forall (fun z => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have h1 := correction_integrable h δ
  have h2 : Integrable (fun z => correction s δ (circleMap s z)) μ :=
    (h.integrable_comp h1.aestronglyMeasurable).2 h1
  have h3 : Integrable (fun z => cos (contact s)*cos δ - cos (z+δ)) μ := (integrable_const (μ:=μ) (cos (contact s)*cos δ)).sub h0
  have he := integral_map (μ:=μ) h.measurable.aemeasurable
    (correction_measurable s δ).aestronglyMeasurable
  rw [h.map_eq] at he
  refine ⟨(h3.add h2).sub h1,?_⟩
  unfold cost
  have h4 : Integrable (fun z => cos (contact s)*cos δ - cos (z+δ) +
      correction s δ (circleMap s z)) μ := h3.add h2
  rw [integral_sub h4 h1,integral_add h3 h2,
    integral_sub (integrable_const _) h0,←he]
  simp

end PeakDigits
