import ReflectedPins.BadIndices

/-! A square-root estimate for the total cost of exceptional capacities. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


theorem bounded_count (s : Finset ℕ) {K A : ℝ} (hk : 1 ≤ K)
    (h : (∑ k ∈ s, (k:ℝ)) ≤ A*K^2) :
    (s.card:ℝ) ≤ (A+2)*K := by
  have hp := zero_lt_one.trans_le hk
  let e (k : ℕ) := if (k:ℝ) < K then K else 0
  have hh : ∑ k ∈ s, e k ≤ 2*K^2 := by
    have hs : (s.filter fun k : ℕ => (k:ℝ) < K) ⊆ range ⌈K⌉₊ := by
      intro k h'
      apply mem_range.mpr
      exact Nat.cast_lt.mp ((mem_filter.mp h').2.trans_le (Nat.le_ceil K))
    have hn : ((s.filter fun k : ℕ => (k:ℝ) < K).card:ℝ) ≤ 2*K := by
      have ht := card_le_card hs
      rw [card_range] at ht
      exact (Nat.cast_le.mpr ht).trans (by linarith only [Nat.ceil_lt_add_one hp.le,hk])
    unfold e
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hn hp.le]
  have he (k : ℕ) (_ : k ∈ s) : K ≤ k+e k := by
    unfold e
    split
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · rename_i hn
      exact le_add_of_le_of_nonneg (le_of_not_gt hn) le_rfl
  have hw := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hw
  apply le_of_mul_le_mul_right _ hp
  linarith only [h,hh,hw]

def floorCost (p q C r : ℝ) := C*(weightCost p q C r+2)

namespace Rows

variable {n b d : ℕ} {p q E C r : ℝ} (R : Rows n p q E)

def penalty (C : ℝ) (b k : ℕ) := max (C-R.c b k) 0

theorem large {b : ℕ} (hb : b ∈ R.S) : 1 ≤ √(n*E) := by
  apply one_le_sqrt.mpr
  have hn : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by have := R.support_limit hb;omega)
  exact one_le_mul_of_one_le_of_one_le hn R.size

theorem floor_sum (g : Gain p q C r) (hc : R.Gap C r)
    (hb : b ∈ R.S) (hd : d ≤ b) (h : R.Dense C b d) :
    (∑ k ∈ range d, R.penalty C b k) ≤ floorCost p q C r*√(n*E) := by
  have hw := R.weighted_bad g hc hb hd h
  have hh : ((R.bad C b d).card:ℝ) ≤ (weightCost p q C r+2)*√(n*E) := by
    apply bounded_count _ (R.large hb)
    rw [sq_sqrt (mul_nonneg (Nat.cast_nonneg _) R.pos.le)]
    exact hw
  have he (k : ℕ) (_ : k ∈ range d) :
      R.penalty C b k ≤ if R.c b k < C then C else 0 := by
    unfold penalty
    split
    · exact max_le (sub_le_self _ (R.nonneg _)) g.charge
    · rename_i hn
      exact max_le (sub_nonpos.mpr (le_of_not_gt hn)) le_rfl
  have hk := sum_le_sum he
  rw [←sum_filter,sum_const,nsmul_eq_mul] at hk
  unfold floorCost
  unfold bad at hh
  linarith only [hk,mul_le_mul_of_nonneg_left hh g.charge]

end Rows

end ReflectedPins
