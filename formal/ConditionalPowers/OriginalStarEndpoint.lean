import ConditionalPowers.OriginalMixedStarEdges
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic
noncomputable section
open MeasureTheory Function Set
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalStarEndpoint
/-- The endpoint obstruction uses the null k-volume of the CLASS'S compact example, not simply its dimension k. Any pinned Lipschitz k-output on this source has a null image and its positive law cannot be absolutely continuous. -/
theorem null_image {k:ℕ} (K:Set (Fin k→ℝ)) (m:Measure (Fin k→ℝ)) (positive:0<m K) (zero:volume K=0) (f:(Fin k→ℝ)→(Fin k→ℝ)) {L:ℝ≥0}
    (lf:LipschitzOnWith L f K) (mf:Measurable f):volume (f '' K)=0 ∧ ¬m.map f≪volume:=by
  have h:=lf.hausdorffMeasure_image_le (d:=(Fintype.card (Fin k):ℝ)) (by positivity)
  rw [hausdorffMeasure_pi_real,zero,mul_zero] at h
  have z:=nonpos_iff_eq_zero.mp h
  refine ⟨z,fun ac=>?_⟩
  have bad:=ac z
  exact positive.not_ge ((Measure.le_map_apply_image (μ:=m) mf.aemeasurable K).trans_eq bad)
theorem cube_null {k:ℕ} (U:Fin k→Set ℝ) (i:Fin k) (z:volume (U i)=0):volume (univ.pi U)=0:=by
  rw [volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) z
#print axioms null_image
#print axioms cube_null
end ConditionalPowers.OriginalStarEndpoint
