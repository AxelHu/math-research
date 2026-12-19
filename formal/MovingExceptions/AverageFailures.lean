import MovingExceptions.TransverseWeight

/-! Averaging a quantitative estimate after removing a small set of
cylinders. The integrand need not be bounded by the gain on failures. -/
noncomputable section
namespace MovingExceptions.Strips
open MeasureTheory Function
open scoped ENNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {ξ : Measure Ω} [IsFiniteMeasure ξ]
    [Fintype ι] {C : ι → Set Ω}

theorem sum_weight {ι : Type*} [Fintype ι] {C : ι → Set Ω} {r : ℝ}
    (h : ∑ i, ξ.real (C i) ≤ r) : ∑ i, ξ (C i) ≤ ENNReal.ofReal r := by
  apply le_trans _ (ENNReal.ofReal_le_ofReal h)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), le_refl]

theorem average (hξ : ξ.real Set.univ ≤ 1) (hc : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (Disjoint on C)) (f : ι → ℝ≥0∞) (G H : ℝ≥0∞) (r : ℝ)
    (hG : ∀ i, f i ≤ G)
    (hsmall : ∑ i : {i // H < f i}, ξ.real (C i.val) ≤ r) :
    ∑ i, ξ (C i) * f i ≤ H + ENNReal.ofReal r * G := by
  classical
  have htotal : ∑ i, ξ (C i) ≤ 1 := by
    simpa using sum_weight (disjoint_mass hξ hc hd)
  let penalty := fun i => if H < f i then ξ (C i) else 0
  have hpenalty : ∑ i, penalty i ≤ ENNReal.ofReal r := by
    have he : ∑ i : {i // H < f i}, ξ (C i.val) = ∑ i, penalty i := by
      apply Fintype.sum_of_injective (fun i : {i // H < f i} => i.val) Subtype.val_injective
      · intro i hi
        exact if_neg (fun h => hi ⟨⟨i,h⟩,rfl⟩)
      · intro i
        exact (if_pos i.property).symm
    rw [← he]
    exact sum_weight hsmall
  calc
    _ ≤ ∑ i, (ξ (C i) * H + penalty i * G) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : H < f i
      · rw [show penalty i = ξ (C i) from if_pos h]
        exact (mul_le_mul_right (hG i) _).trans (le_add_self)
      · exact (mul_le_mul_right (le_of_not_gt h) _).trans (le_self_add)
    _ = (∑ i, ξ (C i)) * H + (∑ i, penalty i) * G := by
      rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    _ ≤ _ := add_le_add (mul_le_of_le_one_left' htotal) (mul_le_mul_left hpenalty _)

end MovingExceptions.Strips
