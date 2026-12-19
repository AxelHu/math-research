import ConditionalPowers.PinSlabRate
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Normed.Operator.Basic

/-! A single missed cylinder pays a fixed fraction of the mass, uniformly
in the scalar row. All remaining cylinders are tested at a larger radius. -/
noncomputable section
namespace ConditionalPowers.PinSlab
open MeasureTheory Set Finset

variable {I X : Type*} [Fintype I]

theorem positive_min (p : I → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ i, 0 < p i → ε ≤ p i := by
  classical
  by_cases h : ∃ i, 0 < p i
  · let s := Finset.univ.filter fun i => 0 < p i
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj,hj'⟩ := exists_min_image s p ⟨i, mem_filter.mpr ⟨mem_univ i,hi⟩⟩
    have hpos := (mem_filter.mp hj).2
    exact ⟨min (p j) (1/2), lt_min hpos (by norm_num), (min_le_right ..).trans_lt (by norm_num),
      fun k hk => (min_le_left ..).trans (hj' k (mem_filter.mpr ⟨mem_univ k,hk⟩))⟩
  · exact ⟨1/2,by norm_num,by norm_num,fun i hi => (h ⟨i,hi⟩).elim⟩

theorem pay (p w : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    {B ε : ℝ} (hB : 0 ≤ B) (hi : ∀ i, 0 < p i → w i ≤ B)
    (j : I) (hj : ε ≤ p j) (hz : w j = 0) :
    ∑ i, p i * w i ≤ (1-ε)*B := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hz, mul_zero, add_zero]
  calc
    _ ≤ ∑ i ∈ Finset.univ.erase j, p i * B := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hp i).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hi i h) (hp i)
    _ = (1-p j)*B := by
      rw [← Finset.sum_mul, ← hp', ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left hj _) hB

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]

def slab (L : X →L[ℝ] ℝ) (c r : ℝ) : Set X := {x | |L x - c| ≤ r}

omit [MeasurableSpace X] in
theorem pullback {L : X →L[ℝ] ℝ} {A : X →L[ℝ] X} (b : X) (c : ℝ)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ) (ha : ρ ≤ ‖L.comp A‖) :
    ∃ R : X →L[ℝ] ℝ, ‖R‖ = 1 ∧ ∃ t : ℝ,
      (fun x => b+A x) ⁻¹' slab L c r ⊆ slab R t (r/ρ) := by
  let a := ‖L.comp A‖
  have h : 0 < a := hρ.trans_le ha
  refine ⟨a⁻¹ • (L.comp A), (norm_smul_of_nonneg (inv_nonneg.mpr h.le) _).trans
    (inv_mul_cancel₀ h.ne'), a⁻¹*(c - L b), ?_⟩
  intro x hx
  change |L (b + A x) - c| ≤ r at hx
  rw [map_add] at hx
  change |a⁻¹*L (A x) - a⁻¹*(c-L b)| ≤ r/ρ
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr h), inv_mul_eq_div,
    show L (A x) - (c-L b) = L b + L (A x) - c by ring]
  exact (div_le_div_of_nonneg_right hx h.le).trans (div_le_div_of_nonneg_left hr hρ ha)

end ConditionalPowers.PinSlab
