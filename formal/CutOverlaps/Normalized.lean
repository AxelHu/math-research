import CutOverlaps.Conditional
import Mathlib.Probability.ConditionalProbability

/-! The unnormalized entropy of a report on B agrees exactly
with the probability of B times the ordinary conditional entropy
for the normalized restriction. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {B : Set Ω}

theorem positive_cells (P : Cells Ω) (B : Set Ω) :
    ∀ᵐ x ∂μ, x ∈ B → μ.real (B ∩ P.atPoint x) ≠ 0 := by
  have a : ∀ U : P.parts, ∀ᵐ x ∂μ, x ∈ B ∩ U.val → μ.real (B ∩ U.val) ≠ 0 := by
    intro U
    by_cases h : μ.real (B ∩ U.val) = 0
    · have n := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
      have e : ∀ᵐ x ∂μ, x ∉ B ∩ U.val := by simpa only [ae_iff,not_not,setOf_mem_eq] using n
      exact e.mono fun _ hx hi => (hx hi).elim
    exact ae_of_all _ fun _ _ => h
  filter_upwards [ae_all_iff.mpr a] with x hx
  exact fun hb => hx ⟨_,P.finite.mem_toFinset.mpr (mem_range_self x)⟩ ⟨hb,P.mem x⟩

omit [IsFiniteMeasure μ] in
theorem normalized_cost (hB : MeasurableSet B) (b : μ.real B ≠ 0) (P : Cells Ω)
    {x : Ω} (h : μ.real (B ∩ P.atPoint x) ≠ 0) :
    pointCost (ProbabilityTheory.cond μ B) univ P x =
      pointCost μ B P x - bits (μ.real B) := by
  have e : (ProbabilityTheory.cond μ B).real (P.atPoint x) =
      μ.real (B ∩ P.atPoint x) / μ.real B := by
    rw [measureReal_def,ProbabilityTheory.cond_apply hB,ENNReal.toReal_mul,
      ENNReal.toReal_inv,mul_comm,div_eq_mul_inv]
    rfl
  rw [pointCost,pointCost,univ_inter,e,bits,bits,bits,Real.log_div h b]
  ring

theorem normalized_entropy (hB : MeasurableSet B) (X Y : Cells Ω) :
    entropy μ B X Y = μ.real B * entropy (ProbabilityTheory.cond μ B) univ X Y := by
  by_cases b : μ.real B = 0
  · rw [entropy,setIntegral_measure_zero _ ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp b),
      b,zero_mul]
  let f := score (ProbabilityTheory.cond μ B) univ X Y
  have e : (∫ x, f x ∂ProbabilityTheory.cond μ B) =
      (μ.real B)⁻¹ * ∫ x in B, f x ∂μ := by
    rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
    rfl
  unfold entropy
  rw [setIntegral_univ,e,←mul_assoc,mul_inv_cancel₀ b,one_mul]
  apply setIntegral_congr_ae hB
  filter_upwards [positive_cells μ (Y.pair X) B,positive_cells μ Y B] with x h1 h2
  intro hx
  unfold f score
  rw [normalized_cost μ hB b _ (h1 hx),normalized_cost μ hB b _ (h2 hx)]
  ring

end CutOverlaps.Cells
