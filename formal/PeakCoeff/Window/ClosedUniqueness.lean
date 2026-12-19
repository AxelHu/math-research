import PeakCoeff.Window.OrientedBound
import PeakCoeff.Window.ExactInterval

/-! Uniqueness holds all the way to the endpoints, where the
pointwise equality set is larger than the optimal periodic orbit. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real MeasureTheory Measure
open scoped ENNReal

theorem alternating_average (s : ℕ) (δ : ℝ) :
    (∫ z,observable δ z ∂alternating s)=mean s δ := by
  have h (a : ℝ) : Integrable (observable δ) (dirac a) :=
    integrable_dirac (by finiteness)
  rw [alternating,integral_smul_measure,integral_add_measure (h _) (h _),integral_dirac,integral_dirac,
    ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul,observable,observable,mean,
    cos_add,cos_add,cos_neg,sin_neg]
  ring

theorem closed_maximum {s : ℕ} (hs : 3≤s) {δ : ℝ} (hd : |δ|≤threshold s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : MeasurePreserving (PeakDigits.circleMap s) μ μ) :
    (∫ z,cos (z+δ) ∂μ) ≤ mean s δ ∧
    ((∫ z,cos (z+δ) ∂μ) = mean s δ ↔ μ=alternating s) := by
  obtain ⟨V,hv⟩ := endpoint_branch hs
  have h1 := hv.oriented hs h (left_orientation s)
  have h2 := hv.oriented hs h (right_orientation s)
  have hn : (fun z => observable (threshold s) (-z)) = observable (-threshold s) := by
    funext z
    rw [observable,observable,show -z+threshold s = -(z+ -threshold s) by ring,cos_neg]
  rw [hn] at h2
  simp only [id_eq] at h1
  obtain ⟨l,r,hl,hr,ht,he,hf⟩ := phase_mix (angle_range hs).1 (angle_range hs).2 hd
  have hi (d : ℝ) : Integrable (observable d) μ :=
    observable_integrable μ d (ρ:=id) continuous_id
  have hi' (d c : ℝ) : Integrable (fun z => c*observable d z) μ := (hi d).const_mul c
  have hg : (∫ z,cos (z+δ) ∂μ)=l*(∫ z,observable (threshold s) z ∂μ)+
      r*(∫ z,observable (-threshold s) z ∂μ) := by
    change (∫ z,observable δ z ∂μ)=_
    simp_rw [hf]
    rw [integral_add (hi' _ _) (hi' _ _),integral_const_mul,integral_const_mul]
  have hm : mean s δ=l*mean s (threshold s)+r*mean s (threshold s) := by
    rw [cos_neg] at he
    unfold mean
    rw [he]
    ring
  have hb := mul_le_mul_of_nonneg_left h1.1 hl
  have hc := mul_le_mul_of_nonneg_left h2.1 hr
  refine ⟨by rw [hg,hm]; exact add_le_add hb hc,?_,?_⟩
  · intro heq
    rw [hg,hm] at heq
    by_cases hp : 0<l
    · apply h1.2
      exact mul_left_cancel₀ hp.ne' (by linarith only [hb,hc,heq])
    · have hp' : 0<r := by linarith only [ht,hp]
      apply h2.2
      exact mul_left_cancel₀ hp'.ne' (by linarith only [hb,hc,heq])
  · rintro rfl
    exact alternating_average s δ

theorem sharp_window {s : ℕ} (hs : 3≤s) :
    0<threshold s ∧ threshold s<π/4 ∧
    MeasurePreserving (PeakDigits.circleMap s) (alternating s) (alternating s) ∧
    (∀ δ : ℝ, |δ|≤π →
      (average s (-π/((s:ℝ)-1)+δ)=2*cos (π/((s:ℝ)+1))*cos δ ↔ |δ|≤threshold s) ∧
      (threshold s< |δ| →
        2*cos (π/((s:ℝ)+1))*cos δ < average s (-π/((s:ℝ)-1)+δ))) ∧
    ∀ δ : ℝ, |δ|≤threshold s →
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        MeasurePreserving (PeakDigits.circleMap s) μ μ →
        (∫ z,cos (z+δ) ∂μ) ≤ cos (π/((s:ℝ)+1))*cos δ ∧
        ((∫ z,cos (z+δ) ∂μ)=cos (π/((s:ℝ)+1))*cos δ ↔ μ=alternating s) :=
  ⟨(angle_range hs).1,(angle_range hs).2,alternating_invariant hs,
    exact_interval hs,fun _ hd μ _ h => closed_maximum hs hd μ h⟩

end PeakWindow
