import EntropySecondOrder.Ratio
import EntropySecondOrder.AverageBound
import EntropyIncrements.ExactPower

/-!
# Equality above the first splice point
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

variable {J : Type*} [Fintype J] {w L : J → ℝ} {H : ℝ} (D : RealData w H L)

def sumPower (w L : J → ℝ) (c : ℝ) := ∑ j, w j * splice c (exp (L j))

theorem power_on_active {c : ℝ} (hc : 1 < c) (hw : ∀ j, 0 ≤ w j) (hL : ∀ j, 0 ≤ L j)
    (ha : ∀ j, 0 < w j → 0 < L j → L j = H) :
    sumPower w L c = RealData.activeWeight w L * splice c (exp H) := by
  rw [RealData.activeWeight,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  split
  · next h => rw [ha j h.1 h.2]
  · next h =>
      rcases (hw j).eq_or_lt with h₀|h₀
      · rw [← h₀,zero_mul,zero_mul]
      have hz := (hL j).antisymm (le_of_not_gt fun h₁ => h ⟨h₀,h₁⟩)
      rw [← hz,exp_zero,splice_one hc.le,mul_zero,zero_mul]

include D in
theorem below_strict {c : ℝ} (hc : 63 < c) (hH : 63 < exp H)
    (hb : sumPower w L 63 ≤ splice 63 (exp H))
    (i : J) (hi : 0 < w i) (hL : 0 < L i) (hiH : L i < H) :
    sumPower w L c < splice c (exp H) := by
  let d := splice c (exp H) / splice 63 (exp H)
  have h₆ : (1:ℝ) < 63 := by norm_num
  have h₀ := h₆.trans hH
  have hd : 0 < d := div_pos (splice_pos (h₆.trans hc) h₀) (splice_pos h₆ h₀)
  have he : d * splice 63 (exp H) = splice c (exp H) :=
    div_mul_cancel₀ _ (splice_pos h₆ h₀).ne'
  have hl {j : J} (hz : 0 < L j) (ht : L j < H) :
      splice c (exp (L j)) < d * splice 63 (exp (L j)) := by
    have hx := one_lt_exp_iff.mpr hz
    exact (div_lt_iff₀ (splice_pos h₆ hx)).mp (ratio_strict hc hx (exp_lt_exp.mpr ht) hH)
  calc
    sumPower w L c < ∑ j, w j * (d * splice 63 (exp (L j))) := by
      refine sum_lt_sum ?_ ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hl hL hiH) hi⟩
      intro j _
      apply mul_le_mul_of_nonneg_left _ (D.weight j)
      rcases (D.part_le j).eq_or_lt with ha|ha
      · rw [ha,he]
      rcases (profile_nonnegative (D.part j)).eq_or_lt with hz|hz
      · rw [← hz, exp_zero, splice_one (h₆.trans hc).le, splice_one h₆.le, mul_zero]
      exact (hl hz ha).le
    _ = d * sumPower w L 63 := by
      rw [sumPower,mul_sum]
      exact sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ ≤ d * splice 63 (exp H) := mul_le_mul_of_nonneg_left hb hd.le
    _ = splice c (exp H) := he

end EntropySecondOrder
