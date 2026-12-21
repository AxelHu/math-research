import ReflectedPins.Corner

/-! The two translates have the same output coordinate. This costs one activity row and one angular column. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

namespace Band

variable {n p i j k a b l L : ℕ} {q E δ τ ρ : ℝ} (D : Band n p q E)

theorem gap_item (hd : 0 < δ) (hq : 0 < D.Q δ i k) (h : D.B i (j+k) ≠ 1) :
    δ ≤ D.miss j k := by
  have hw : (i:ℝ)+δ < D.α k := ramp_active hd hq
  exact le_max_of_le_left (by linarith only [D.B_zero h,hw])

theorem union_item {t : ℕ} (hd : 0 < δ) (hq : 0 < D.Q δ i k) (j : ℕ) :
    δ*(D.Q δ i j + D.P (t+j)-D.P (t+j)*D.Q δ i j) ≤
      δ*D.B i (t+k+j)+(D.miss (t+k) j+D.P (t+j)*D.miss (t+j) k) := by
  have hu := mul_le_of_le_one_right hd.le (D.Q_unit δ i j).2
  have hc := mul_nonneg hd.le (D.B_unit i (t+k+j)).1
  have h₁ : 0 ≤ D.miss (t+k) j := le_max_right _ _
  have h₂ : 0 ≤ D.miss (t+j) k := le_max_right _ _
  rcases D.binary (t+j) with hp|hp
  · rw [hp,zero_mul,zero_mul,add_zero,sub_zero,add_zero]
    by_cases h : D.B i (t+k+j) = 1
    · rw [h,mul_one]
      exact hu.trans (le_add_of_nonneg_right h₁)
    rcases (D.Q_unit δ i j).1.eq_or_lt with hv|hv
    · rw [←hv,mul_zero]
      exact add_nonneg hc h₁
    · exact hu.trans ((D.gap_item hd hv h).trans (le_add_of_nonneg_left hc))
  · rw [hp,one_mul,one_mul,add_sub_cancel_left,mul_one]
    by_cases h : D.B i (t+k+j) = 1
    · rw [h,mul_one]
      exact le_add_of_nonneg_right (add_nonneg h₁ h₂)
    rw [show t+k+j = t+j+k by omega] at h
    exact (D.gap_item hd hq h).trans (le_add_of_nonneg_left (add_nonneg hc h₁) |>.trans
      (le_of_eq (add_assoc _ _ _)))

theorem union_bound (W : Wide E δ L) {t : ℕ} (ht : t+2*L ≤ n) (hk : k < L)
    (hp : D.P (t+k) = 1) (hq : 0 < D.Q δ i k) (hc : D.bill t L k ≤ E/δ^2) :
    seg (D.Q δ i) 0 L+seg D.P t L-contact D.P (D.Q δ i) L t ≤
      seg (D.B i) (t+k) L+δ*L := by
  have hh := sum_le_sum (s:=range L) fun j _ => D.union_item (t:=t) W.pos hq j
  rw [←mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,sum_add_distrib] at hh
  have hv := (add_le_add (D.row_slice (L:=L) (by omega) hp) hc).trans W.costs
  have he : seg (D.Q δ i) 0 L = ∑ j ∈ range L, D.Q δ i j := by simp [seg]
  rw [he]
  unfold bill at hv
  unfold seg contact
  apply le_of_mul_le_mul_left _ W.pos
  linarith only [hh,hv]

end Band

end Shear

end ReflectedPins
