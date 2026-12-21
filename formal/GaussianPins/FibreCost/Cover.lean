import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic

/-! Countable covers at prescribed radii with arbitrarily small
additive cost. Source sets need not be measurable. -/

noncomputable section
namespace FibreCost
open MeasureTheory Measure Metric Set Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {E : Set X} {s : ℝ}

def mesh (n : ℕ) : ℝ≥0∞ := (n:ℝ≥0∞)⁻¹

lemma mesh_positive (n : ℕ) : 0<mesh n :=
  ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

lemma mesh_limit : Tendsto mesh atTop (𝓝 0) := ENNReal.tendsto_inv_nat_nhds_zero

theorem almost_cover (hs : 0<s) (he : μH[s] E≠∞) (n : ℕ) :
    ∃ T : ℕ → Set X, E ⊆ ⋃ i, T i ∧ (∀ i, ediam (T i)≤mesh n) ∧
      ∑' i, ediam (T i)^s ≤ μH[s] E+mesh n := by
  have hr := mesh_positive n
  have hl : (⨅ (T : ℕ → Set X) (_ : E ⊆ ⋃ i, T i) (_ : ∀ i, ediam (T i)≤mesh n),
      ∑' i, ⨆ _ : (T i).Nonempty, ediam (T i)^s) ≤ μH[s] E := by
    rw [hausdorffMeasure_apply]
    exact le_iSup_of_le (mesh n) (le_iSup_of_le hr le_rfl)
  have h := hl.trans_lt (ENNReal.lt_add_right he hr.ne')
  simp only [iInf_lt_iff] at h
  obtain ⟨T,hc,hm,hb⟩ := h
  refine ⟨T,hc,hm,le_trans ?_ hb.le⟩
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hi : (T i).Nonempty
  · exact le_iSup_of_le hi le_rfl
  rw [not_nonempty_iff_eq_empty.mp hi,ediam_empty,ENNReal.zero_rpow_of_pos hs]
  exact zero_le _

end FibreCost
