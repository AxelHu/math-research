import EntropyIncidence.Tangent

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {p : ι → ℝ} {m q : ℝ}

def active (p : ι → ℝ) : Finset ι := Finset.univ.filter fun i => 0 < p i

@[simp] theorem mem_active (p : ι → ℝ) (i : ι) : i ∈ active p ↔ 0 < p i := by
  simp [active]

theorem sum_active (hp : ∀ i, 0 ≤ p i) (f : ℝ → ℝ) (h : f 0 = 0) :
    ∑ i ∈ active p, f (p i) = ∑ i, f (p i) := by
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  rw [le_antisymm (not_lt.mp (mt (mem_active p i).mpr hi)) (hp i), h]

theorem split_lower (hp : ∀ i, 0 ≤ p i) (q : ℝ) :
    charge q (∑ i, p i) ≤ ∑ i, charge q (p i) := by
  rw [charge, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases eq_or_lt_of_le (hp i) with h|h
  · rw [← h, zero_mul, charge_zero]
  have hl := Finset.single_le_sum (f := p) (fun i _ => hp i) (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_left
    ((encode_strict q).monotone (neg_le_neg (log_le_log h hl))) h.le

theorem sum_charge_bound (hp : ∀ i, 0 ≤ p i) (hq : 0 ≤ q) {a : ℝ} (ha : 0 < a) :
    ∑ i, charge q (p i) ≤
      (∑ i, p i) * encode q (-log a) +
       ((active p).card * a - ∑ i, p i) * exp ((1-q)*(-log a)) := by
  rw [← sum_active hp (charge q) (charge_zero q)]
  apply (Finset.sum_le_sum fun i (_ : i ∈ active p) => charge_tangent (hp i) ha hq).trans_eq
  have hs : ∑ i ∈ active p, p i = ∑ i, p i := sum_active hp id rfl
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
    hs, Finset.sum_const, nsmul_eq_mul]

theorem split_upper (hp : ∀ i, 0 ≤ p i) (hq : 0 ≤ q) (hm : 0 < m)
    (hn : ((active p).card : ℝ) ≤ m) :
    ∑ i, charge q (p i) ≤
        (∑ i, p i) * encode q (-log (∑ i, p i) + log m) := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hp i)) with h|h
  · have hz (i : ι) : p i = 0 := le_antisymm
      ((Finset.single_le_sum (f := p) (fun i _ => hp i) (Finset.mem_univ i)).trans h.ge) (hp i)
    simp [hz]
  have ha := div_pos h hm
  have hb := mul_le_mul_of_nonneg_right hn ha.le
  rw [mul_div_cancel₀ _ hm.ne'] at hb
  apply (sum_charge_bound hp hq ha).trans
  rw [log_div h.ne' hm.ne', neg_sub, sub_eq_neg_add]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) (exp_pos _).le)

end EntropyIncidence
