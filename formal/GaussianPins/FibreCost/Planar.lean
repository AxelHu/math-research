import GaussianPins.FibreCost.Singular
import GaussianPins.OnePin

/-! The critical slices of every planar system whose normalized
Hausdorff measure projects singularly. -/
noncomputable section
namespace FibreCost
open MeasureTheory Measure Metric Set Filter Topology GaussianPins
open scoped ENNReal NNReal

theorem project_contraction (v : Circle) : LipschitzWith 1 (project v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,project,←Complex.sub_re,←mul_sub]
  exact (Complex.abs_re_le_norm _).trans_eq (by
    rw [norm_mul,Circle.norm_coe,one_mul,Complex.dist_eq])

def Critical (s : ℝ≥0) (A : Set ℂ) (v : Circle) :=
  ∀ᵐ y ∂(volume : Measure ℝ),
    μH[(s:ℝ)-1] (A ∩ project v ⁻¹' {y})=0 ∧
    dimH (A ∩ project v ⁻¹' {y})≤ENNReal.ofReal ((s:ℝ)-1)

variable {s : ℝ≥0} {A : Set ℂ} {M : ℕ} {v u : Circle} {μ : Measure ℂ}
  {r : ℝ} {d : Fin M → ℂ}

theorem critical_projection (hs : 1<s) (hr : Regular r u s d A μ)
    (h : μ.map (project v) ⟂ₘ volume) : Critical s A v := by
  have hn : (μH[(s:ℝ)]).restrict A ≪ μ := by
    obtain ⟨_,_,_,_,_,_,_,_,hn⟩ := hr
    rw [hn]
    intro T ht
    rw [Measure.smul_apply,smul_eq_mul,ht,mul_zero]
  have he : (1:ℝ)<(s:ℝ) := hs
  have ha := real_slices (project_contraction v) he hn h
  filter_upwards [ha] with y hy
  refine ⟨hy,?_⟩
  let t : ℝ≥0 := ⟨(s:ℝ)-1,(sub_pos.mpr he).le⟩
  have hd : μH[(t:ℝ)] (A ∩ project v ⁻¹' {y})≠∞ := hy ▸ ENNReal.zero_ne_top
  have hdim := dimH_le_of_hausdorffMeasure_ne_top hd
  change dimH (A ∩ project v ⁻¹' {y})≤ENNReal.ofReal (t:ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  exact hdim

end FibreCost
