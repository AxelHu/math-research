import EntropySecondOrder.Correction

/-!
# Dropping the correction while retaining a strict margin at 64
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

variable {J : Type*} [Fintype J] {w L : J → ℝ} {H : ℝ} (D : RealData w H L)

include D in
theorem plain_adaptive (hb : sumPower w L 63 ≤ splice 63 (exp H)) :
    (∑ j, w j * exp (2*L j)) ≤ exp (2*H) + min (exp H) 63 * ((∑ j, w j)-1) := by
  rcases (profile_nonnegative D.full).eq_or_lt with hh|hh
  · have hz (j) := (profile_nonnegative (D.part j)).antisymm
      ((D.part_le j).trans hh.ge)
    simp [← hz,← hh]
  let T := min (exp H) 63
  have ht : 1 < T := lt_min (one_lt_exp_iff.mpr hh) (by norm_num)
  apply le_trans _ (adaptive_bound (by norm_num : (1:ℝ) < 63) hh D.part_le hb)
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (D.weight j)
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sub_pos.mpr ht).le)

include D in
theorem plain (hb : sumPower w L 63 ≤ splice 63 (exp H)) (hw : 1 ≤ ∑ j, w j) :
    (∑ j, w j * exp (2*L j)) ≤ exp (2*H) + 64 * ((∑ j, w j)-1) :=
  (plain_adaptive D hb).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by norm_num : (63:ℝ) ≤ 64))
      (sub_nonneg.mpr hw)) _)

include D in
theorem plain_strict (hb : sumPower w L 63 ≤ splice 63 (exp H)) (hw : 1 < ∑ j, w j) :
    (∑ j, w j * exp (2*L j)) < exp (2*H) + 64 * ((∑ j, w j)-1) :=
  (plain_adaptive D hb).trans_lt (add_lt_add_right
    (mul_lt_mul_of_pos_right ((min_le_right _ _).trans_lt (by norm_num : (63:ℝ) < 64))
      (sub_pos.mpr hw)) _)

include D in
theorem strict_of_active {c : ℝ}
    (hb : sumPower w L c ≤ splice c (exp H))
    (he : sumPower w L c = splice c (exp H) → RealData.activeWeight w L = 1)
    (hw : 1 < ∑ j, w j) (hL : ∀ j, 0 < L j) :
    sumPower w L c < splice c (exp H) := by
  have ha : RealData.activeWeight w L = ∑ j, w j := by
    refine sum_congr rfl fun j _ => ?_
    rcases (D.weight j).eq_or_lt with hj|hj
    · simp [← hj]
    exact if_pos ⟨hj,hL j⟩
  exact hb.lt_of_ne fun h => hw.ne (he h ▸ ha)

end EntropySecondOrder
