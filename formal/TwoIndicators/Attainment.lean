import TwoIndicators.Probability

/-!
Any maximizing measurable pair at positive mixture weights has
positive intersection and exactly the height ratio of the scalar peak.
-/

noncomputable section
namespace TwoIndicators

open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]
variable {T W : Set Ω} {p q l r c d h g t A B U V : ℝ}

theorem peak_above_one (hpq : p.HolderConjugate q) (w : Arc p c d)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c d t = d/c) :
    1 < (profileAt p q c d t)^p := by
  obtain ⟨x,y,z,hz,h⟩ := (equal_cost_maximum hpq w).1
  have hmax := arbitrary_maximum hpq w ht he
  have h₁ := hmax.2 (show 1+(c+d-1)^p ∈ _ from ⟨x,y,z,z,hz,h⟩)
  have hk := sub_pos.mpr (w.sum_gt hpq.lt)
  exact (lt_add_of_pos_right _ (Real.rpow_pos_of_pos hk p)).trans_le h₁

theorem optimal_rescale (hpq : p.HolderConjugate q) (w : Arc p c d)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c d t = d/c)
    (f : Data q A B U V) (hm : score p q c d A B U V = (profileAt p q c d t)^p) :
    ∃ z : ℝ, 0 < z ∧ Feasible q (z*A) (z*B) (z*U) (z*V) ∧
      mixture p c d (z*A) (z*B) (z*U) (z*V) = profileAt p q c d t := by
  rcases f.overlap with h|h
  · obtain ⟨z,hz,hD,hscore⟩ := rescale hpq w f
    have hf := (feasible_iff (mul_nonneg hz.le f.left) (mul_nonneg hz.le f.right)
      (mul_pos hz h.1) (mul_pos hz h.2)).2 hD.le
    have hmp := mixture_pos p w hf
    have hub := peak_bound hpq w ht he hf
    refine ⟨z,hz,hf,le_antisymm hub ?_⟩
    exact (Real.rpow_le_rpow_iff (hmp.trans_le hub).le hmp.le hpq.pos).mp
      (hm.symm.trans hscore).le
  · have hbound : score p q c d A B U V ≤ 1 := by
      apply raw_upper hpq w le_rfl f
      intro z _ hf
      have hu := hf.first
      rw [h.1,mul_zero] at hu
      exact (lt_irrefl _ hu).elim
    exact ((peak_above_one hpq w ht he).not_ge (hm ▸ hbound)).elim

theorem measurable_height (μ : Measure Ω) [IsFiniteMeasure μ] (hpq : p.HolderConjugate q)
    (hl : 0 < l) (hr : 0 < r) (hs : l+r = 1)
    (hh : 0 < h) (hg : 0 < g) (hT : MeasurableSet T) (hW : MeasurableSet W)
    (hD : 0 < sSup (assignments μ q h g T W))
    (ht : t ∈ Ioo (0:ℝ) 1)
    (he : ratioAt p q (l^p⁻¹) (r^p⁻¹) t = r^p⁻¹ / l^p⁻¹)
    (hm : testedScore μ p q l r h g T W = (profileAt p q (l^p⁻¹) (r^p⁻¹) t)^p) :
    0 < μ.real (T ∩ W) ∧ h/g = t*r/((1-t)*l) := by
  have w := weights_arc hpq.pos hl hr hs
  have f := membership_data μ hpq hh hg hT hW hD
  rw [score_identity μ hpq hl.le hr.le hh.le hg.le hT hW] at hm
  obtain ⟨z,hz,hf,hx⟩ := optimal_rescale hpq w ht he f hm
  have hi : 0 < μ.real (T ∩ W) := by
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := T ∩ W)) with hi|hi
    · have hpos := hf.first
      rw [← hi,mul_zero,mul_zero] at hpos
      exact (lt_irrefl _ hpos).elim
    · exact hi
  have hratio := height_ratio hpq w ht he hf hx
  rw [mul_left_comm z (h^p⁻¹),mul_left_comm z (g^p⁻¹),
    height_conversion hpq.pos hh hg (mul_pos hz hi),
    Real.rpow_inv_rpow hl.le hpq.ne_zero,Real.rpow_inv_rpow hr.le hpq.ne_zero] at hratio
  exact ⟨hi,hratio⟩

end TwoIndicators
