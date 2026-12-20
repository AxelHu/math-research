import AtomicProfiles.Uniform
import SpectralThresholds.Circle

/-! Uniform laws on finite sets, including a lower bound on the mass
outside a set of prescribed cardinality. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory ProbabilityTheory Finset

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

lemma uniform_mean (s : Finset α) (f : α → ℝ) :
    (∫ x, f x ∂uniformOn (s:Set α)) = (s.card:ℝ)⁻¹ * ∑ x ∈ s, f x := by
  have hf : IntegrableOn f (s:Set α) Measure.count := by
    have hs : (s:Set α) = ⋃ x ∈ s, ({x}:Set α) := by ext x; simp
    rw [hs, integrableOn_finset_iUnion]
    intro x _
    exact integrableOn_singleton (by finiteness) (by simp)
  rw [uniformOn, ProbabilityTheory.cond, integral_smul_measure,
    Measure.count_apply_finset, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    setIntegral_finset s hf]
  simp only [smul_eq_mul, measureReal_def, Measure.count_singleton,
    ENNReal.toReal_one, one_mul]

lemma uniform_missed (s A : Finset α) (hs : 0 < s.card) {c : ℝ}
    (hc : (A.card:ℝ) ≤ c * s.card) :
    ENNReal.ofReal (1-c) ≤ uniformOn (s:Set α) (A:Set α)ᶜ := by
  classical
  haveI := isProbabilityMeasure_uniformOn s.finite_toSet (Finset.card_pos.mp hs)
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ← measureReal_def,
    probReal_compl_eq_one_sub A.measurableSet, measureReal_def,
    uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  apply sub_le_sub_left
  apply (div_le_iff₀ (by positivity)).mpr
  exact le_trans (by exact_mod_cast (card_le_card (show s ∩ A ⊆ A from inter_subset_right))) hc

end AtomicProfiles
