import ReflectedPins.Wide

/-! Selecting one admissible corner from the overlap, paying the row and the column independently. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

namespace Band

variable {n p i j k a b l L : ℕ} {q E δ τ ρ : ℝ} (D : Band n p q E)

def miss (j k : ℕ) := max (D.α k-D.c (j+k)) 0
def bill (t L k : ℕ) := ∑ j ∈ range L, D.P (t+j)*D.miss (t+j) k

theorem row_slice (hj : j+L ≤ n) (hp : D.P j = 1) :
    (∑ k ∈ range L, D.miss j k) ≤ 2*E := by
  rcases Nat.eq_zero_or_pos L with he|he
  · rw [he,sum_range_zero]
    linarith only [D.size]
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : L ≤ n-j))
      (fun _ _ _ => le_max_right _ _)).trans (D.row j (by omega) hp)

theorem bill_nn (t L k : ℕ) : 0 ≤ D.bill t L k :=
  sum_nonneg fun _ _ => mul_nonneg (D.activity _).1 (le_max_right _ _)

theorem total_bill {t : ℕ} (ht : t+2*L ≤ n) :
    (∑ k ∈ range L, D.bill t L k) ≤ 2*E*L := by
  unfold bill
  rw [sum_comm]
  have hw : (∑ j ∈ range L, ∑ k ∈ range L, D.P (t+j)*D.miss (t+j) k) ≤
      ∑ _ ∈ range L, 2*E := by
    apply sum_le_sum
    intro i hi
    rw [←mul_sum]
    rcases D.binary (t+i) with h|h
    · rw [h,zero_mul]
      linarith only [D.size]
    · rw [h,one_mul]
      exact D.row_slice (by have := mem_range.mp hi;omega) h
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm (L:ℝ)] at hw
  exact hw

theorem corner (W : Wide E δ L) {t : ℕ} (ht : t+2*L ≤ n)
    (h : 2*δ^2*L < contact D.P (D.Q δ i) L t) :
    ∃ k < L, D.P (t+k) = 1 ∧ 0 < D.Q δ i k ∧ D.bill t L k ≤ E/δ^2 := by
  by_contra! he
  have hh : (∑ k ∈ range L, D.P (t+k)*D.Q δ i k*(E/δ^2)) ≤
      ∑ k ∈ range L, D.bill t L k := by
    apply sum_le_sum
    intro k hk
    rcases D.binary (t+k) with hp|hp
    · rw [hp,zero_mul,zero_mul]
      exact D.bill_nn _ _ _
    rw [hp,one_mul]
    rcases (D.Q_unit δ i k).1.eq_or_lt with hq|hq
    · rw [←hq,zero_mul]
      exact D.bill_nn _ _ _
    · have hw := (he k (mem_range.mp hk) hp hq).le
      exact (mul_le_of_le_one_left (div_nonneg D.pay_pos.le (sq_nonneg _))
        (D.Q_unit _ _ _).2).trans hw
  rw [←sum_mul] at hh
  have hs : contact D.P (D.Q δ i) L t * E ≤ (2*E*L)*δ^2 := by
    apply (div_le_iff₀ (pow_pos W.pos 2)).mp
    rw [mul_div_assoc]
    exact hh.trans (D.total_bill ht)
  linarith only [hs,mul_lt_mul_of_pos_right h D.pay_pos]

end Band

end Shear

end ReflectedPins
