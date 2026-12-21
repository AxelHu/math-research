import ReflectedPins.FullCharge

/-! One-sided averaging of the marker sequence, with a uniform loss at every prefix. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

def smooth (P : ℕ → ℝ) (K j : ℕ) := mean P j K

variable {P : ℕ → ℝ} {K : ℕ}

theorem smooth_unit (h : UnitData P) (K : ℕ) : UnitData (smooth P K) :=
  fun j => mean_unit h j K

theorem smooth_sum (P : ℕ → ℝ) (h : 0 < K) (L : ℕ) :
    (∑ j ∈ range L, smooth P K j)*K = ∑ s ∈ range K, seg P s L := by
  rw [sum_mul]
  unfold smooth
  simp only [mean_scale _ _ h]
  unfold seg
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [add_comm j i]

theorem smooth_input (hp : UnitData P) (h : 0 < K) (L : ℕ) :
    seg P 0 L ≤ (∑ j ∈ range L, smooth P K j)+K := by
  have hv := sum_le_sum (s:=range K) fun j hj => show
      seg P 0 L ≤ seg P j L+K by
    have hw := (abs_le.mp (seg_shift hp 0 L j)).1
    rw [zero_add] at hw
    linarith only [hw,(Nat.cast_le.mpr (mem_range.mp hj).le : (j:ℝ) ≤ K)]
  rw [sum_const,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at hv
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr h : 0 < (K:ℝ))
  rw [add_mul,smooth_sum _ h]
  linarith only [hv]

theorem smooth_variation (hp : UnitData P) (h : 0 < K) (L : ℕ) :
    (∑ i ∈ range L, |smooth P K (i+1)-smooth P K i|) ≤ (L:ℝ)/K := by
  have hh := sum_le_sum (s:=range L) fun j _ => show
      |smooth P K (j+1)-smooth P K j| ≤ 1/(K:ℝ) by
    unfold smooth mean
    rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) K)]
    exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_one] using seg_shift hp j K 1)
      (Nat.cast_pos.mpr h).le
  rw [sum_const,card_range,nsmul_eq_mul,mul_one_div] at hh
  exact hh

end Shear

end ReflectedPins
