import PeakCoeff.Window.ArcRigidity

/-! Integration of the sharp endpoint inequality in either orientation.
Equality forces the invariant probability to be the alternating law. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real MeasureTheory Filter
open scoped NNReal

theorem observable_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ)
    {ρ : ℝ → ℝ} (h : Continuous ρ) : Integrable (fun z => observable δ (ρ z)) μ := by
  apply (integrable_const (1:ℝ)).mono' (by unfold observable; fun_prop)
  exact Eventually.of_forall (fun z => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

namespace Branch

variable {s : ℕ} {δ : ℝ} {V : ℝ → ℝ} (hb : Branch s δ V) (hs : 3≤s)
include hb hs

theorem continuous : Continuous V := by
  apply LipschitzWith.continuous (K:=⟨rate s,(rate_pos hs).le⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  exact hb.lip _ _

theorem integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ρ : ℝ → ℝ} (h : Continuous ρ) : Integrable (fun z => V (ρ z)) μ := by
  obtain ⟨C,_,hc⟩ := hb.bound hs
  exact (integrable_const C).mono' ((hb.continuous hs).comp h).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hc _)

theorem oriented {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : MeasurePreserving (PeakDigits.circleMap s) μ μ)
    {ρ : ℝ → ℝ} (ho : Orientation s ρ) :
    (∫ z,observable δ (ρ z) ∂μ) ≤ mean s δ ∧
    ((∫ z,observable δ (ρ z) ∂μ) = mean s δ → μ=alternating s) := by
  let U := fun z => V (ρ z)
  let F := fun z => observable δ (ρ z)
  let D := fun z => mean s δ + U (PeakDigits.circleMap s z) - (F z + U z)
  have he (z : ℝ) : D z=loss s δ V (ρ z) := by
    obtain ⟨k,hk⟩ := ho.step z
    rw [loss,level,hk,hb.periodic.int_mul k]
    rfl
  have hi : Integrable U μ := hb.integrable hs μ ho.continuous
  have hf : Integrable F μ := observable_integrable μ δ ho.continuous
  have ht : Integrable (fun z => U (PeakDigits.circleMap s z)) μ :=
    (h.integrable_comp hi.aestronglyMeasurable).2 hi
  have hl : Integrable (fun z => mean s δ + U (PeakDigits.circleMap s z)) μ :=
    (integrable_const _).add ht
  have hr : Integrable (fun z => F z + U z) μ := hf.add hi
  have hm : (∫ z,D z ∂μ) = mean s δ - (∫ z,F z ∂μ) := by
    unfold D
    have hu : Measurable U := ((hb.continuous hs).comp ho.continuous).measurable
    rw [integral_sub hl hr,integral_add (integrable_const _) ht,integral_add hf hi,
      same_integral h hu]
    simp
  have hn : 0 ≤ᶠ[ae μ] D := by
    filter_upwards [circle_support h] with z hz
    rw [he]
    exact (hb.loss_exact hs (by rw [ho.abs_eq]; exact hz : |ρ z|≤π)).1
  have hp := integral_nonneg_of_ae hn
  rw [hm] at hp
  refine ⟨sub_nonneg.mp hp,fun hmax => ?_⟩
  have hz : (∫ z,D z ∂μ)=0 := hm.trans (sub_eq_zero.mpr hmax.symm)
  have hi' : Integrable D μ := hl.sub hr
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn hi').1 hz
  apply arc_rigidity h hs ho
  filter_upwards [circle_support h,ha] with z hz' hd
  rw [he] at hd
  exact (hb.loss_exact hs (by rw [ho.abs_eq]; exact hz' : |ρ z|≤π)).2.mp hd

end Branch
end PeakWindow
