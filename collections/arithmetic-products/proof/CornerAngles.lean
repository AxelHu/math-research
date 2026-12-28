import CornerSupport
import CornerSource
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.Jacobian

/-! Genuine orthogonal scalar projections. The open angle interval omits
only the vertical direction in the projective line. -/
noncomputable section
namespace CornerProjection
open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped ENNReal NNReal MeasureTheory

namespace Ratio
open Real
variable (p : Ratio)

def angles : Set ℝ := Ioo (-(π/2)) (π/2)

def orthogonal (θ : ℝ) (z : ℝ × ℝ) := cos θ * z.1 + sin θ * z.2
def angular (θ : ℝ) := μH[p.exponent 4] (orthogonal θ '' p.dust)

theorem charts_ae (P : ℝ → Prop) :
    (∀ᵐ θ ∂(volume.restrict angles), P (tan θ)) ↔ ∀ᵐ t : ℝ, P t := by
  rw [ae_restrict_iff' (show MeasurableSet angles from measurableSet_Ioo),ae_iff,ae_iff]
  constructor
  · intro h
    let A : Set ℝ := {θ | ¬ (θ ∈ angles → P (tan θ))}
    have sub : {t | ¬ P t} ⊆ tan '' A := by
      intro t ht
      exact ⟨arctan t,fun hh => ht (by simpa using hh (arctan_mem_Ioo t)),tan_arctan _⟩
    have hf : DifferentiableOn ℝ tan A := by
      intro θ hθ
      have hθ' : θ ∈ angles := Classical.byContradiction (fun hn => hθ (fun hh => (hn hh).elim))
      exact (differentiableAt_tan.mpr (cos_pos_of_mem_Ioo hθ').ne').differentiableWithinAt
    exact measure_mono_null sub
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf h)
  · intro h
    have sub : {θ | ¬ (θ ∈ angles → P (tan θ))} ⊆ arctan '' {t | ¬ P t} := by
      intro θ hθ
      have hθ' : θ ∈ angles := Classical.byContradiction (fun hn => hθ (fun hh => (hn hh).elim))
      exact ⟨tan θ,fun ht => hθ (fun _ => ht), arctan_tan hθ'.1 hθ'.2⟩
    have hf : DifferentiableOn ℝ arctan {t | ¬ P t} :=
      fun x _ => (differentiableAt_arctan x).differentiableWithinAt
    exact measure_mono_null sub
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf h)

theorem scale_null {f g : ℝ × ℝ → ℝ} (c : ℝ) (he : ∀ z, f z = c * g z)
    (h : μH[p.exponent 4] (g '' p.dust) = 0) : μH[p.exponent 4] (f '' p.dust) = 0 := by
  let k : ℝ≥0 := ⟨|c|,abs_nonneg c⟩
  have hf : LipschitzWith k (fun x : ℝ => c*x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul]
    exact le_rfl
  have hb := hf.hausdorffMeasure_image_le (p.exponent_pos (m:=4) (by decide)).le (g '' p.dust)
  rw [h,mul_zero,image_image] at hb
  rw [funext he]
  exact nonpos_iff_eq_zero.mp hb

theorem angular_zero {θ : ℝ} (hθ : θ ∈ angles) :
    p.angular θ = 0 ↔ p.critical (tan θ) = 0 := by
  have hc := (cos_pos_of_mem_Ioo hθ).ne'
  have he (z) : orthogonal θ z = cos θ * proj (tan θ) z := by
    rw [orthogonal,proj,tan_eq_sin_div_cos]
    field_simp
  constructor
  · exact p.scale_null (cos θ)⁻¹ (fun z => by rw [he,inv_mul_cancel_left₀ hc])
  · exact p.scale_null (cos θ) he

theorem angular_positivity :
    (∀ᵐ θ ∂(volume.restrict angles), 0 < p.angular θ) ↔
    (∀ᵐ t : ℝ, 0 < p.critical t) := by
  rw [← charts_ae (fun t => 0 < p.critical t)]
  apply eventually_congr
  filter_upwards [ae_restrict_mem (show MeasurableSet angles from measurableSet_Ioo)] with θ hθ
  exact (pos_iff_ne_zero.trans (not_congr (p.angular_zero hθ))).trans pos_iff_ne_zero.symm

end Ratio
end CornerProjection
