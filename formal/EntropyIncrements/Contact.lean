import EntropyIncrements.IntervalCost

/-!
# Contact with the derivative of the cost

At a minimum in the shift parameter, the envelope is at most
the current level. This forces the needed derivative inequality
in time. Equality forces exact contact in the odds comparison.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

namespace IntervalCost

variable {h b d y z k : ℝ}

theorem contact (hd : d < h/2) (hy : y ∈ Set.Ico (0:ℝ) 1)
    (hz : z < 1) (hc : gain h d * odds y ≤ odds z)
    (hl : z ≤ level h k d) :
    k*y ≤ z ∧ (z ≤ k*y → gain h d * odds y = odds z) := by
  have hm := sub_pos.mpr (gain_gt hd)
  have ha := sub_pos.mpr hy.2
  have hb := sub_pos.mpr hz
  rw [level,le_div_iff₀ hm] at hl
  rw [odds,odds,← mul_div_assoc] at hc ⊢
  have hi := (div_le_div_iff₀ ha hb).mp hc
  have ho := mul_le_mul_of_nonneg_right hl hy.1
  constructor
  · linarith only [hi,ho]
  intro he
  apply (div_eq_div_iff ha.ne' hb.ne').mpr
  linarith only [hi,ho,he]

namespace Parameters

variable (P : Parameters h b)

theorem level_cap (hd : d ∈ Set.Icc 0 P.D) : level h P.k d ≤ P.k*b := by
  have hs := (gain_gt (hd.2.trans_lt P.Dl))
  have ha : gain h d ≤ exp h :=
    exp_le_exp.mpr (by linarith only [hd.1])
  have hle := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr P.kb.le)
  rw [level,div_le_iff₀ (sub_pos.mpr hs)]
  linarith only [P.index,hle]

theorem start (hd : d ∈ Set.Icc 0 P.D) (hz : z < 1)
    (hc : gain h d * odds b ≤ odds z) : level h P.k d ≤ z := by
  by_contra! hl
  have hm := contact (hd.2.trans_lt P.Dl) ⟨P.bp.le,P.bl⟩ hz hc hl.le
  exact hl.not_ge ((P.level_cap hd).trans hm.1)

theorem compare (hd : d ∈ Set.Icc 0 P.D) (hy : 0 ≤ y) (hy' : y ≤ b)
    (hz : z < 1) (hc : gain h d * odds y ≤ odds z)
    (hl : 0 < d → z ≤ level h P.k d) :
    P.k*y ≤ z ∧ (z ≤ P.k*y → gain h d * odds y = odds z) := by
  by_cases he : z ≤ P.k*y
  · apply contact (hd.2.trans_lt P.Dl) ⟨hy,hy'.trans_lt P.bl⟩ hz hc
    rcases hd.1.eq_or_lt with h₀|h₀
    · rw [← h₀,P.level_zero]
      exact he.trans (mul_le_mul_of_nonneg_left hy' P.kp.le)
    · exact hl h₀
  exact ⟨le_of_not_ge he,fun h => (he h).elim⟩

theorem positive_shift (hd : d ∈ Set.Icc 0 P.D) (hy : 0 < y) (hy' : y < b)
    (hz : z < 1) (hc : gain h d * odds y ≤ odds z) (he : z ≤ P.k*y) :
    0 < d := by
  rcases hd.1.eq_or_lt with heq|hp
  · subst d
    have hs : z < level h P.k 0 := he.trans_lt (by
      rw [P.level_zero]
      exact mul_lt_mul_of_pos_left hy' P.kp)
    rw [level,lt_div_iff₀ (sub_pos.mpr (gain_gt (P.Dp.trans P.Dl)))] at hs
    rw [odds,odds,← mul_div_assoc] at hc
    have hl := (div_le_div_iff₀ (sub_pos.mpr (hy'.trans P.bl)) (sub_pos.mpr hz)).mp hc
    linarith only [hl,he,mul_lt_mul_of_pos_right hs hy]
  exact hp

end Parameters
end IntervalCost
end EntropyIncrements
