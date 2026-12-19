import JointCap.GridStrong

/-! Finite histogram estimates for the lower dimension argument.
All powers at order zero are taken on the occupied labels. -/

noncomputable section

open MeasureTheory Real Filter Topology
open scoped Classical

namespace JointCap

variable {B : Type*} {m : B → ℝ} {q v n C : ℝ}

structure FiniteHistogram (m : B → ℝ) : Prop where
  support : {z | 0 < m z}.Finite
  nonneg : ∀ z, 0 ≤ m z
  total : ∑ z ∈ occupiedLabels m, m z = 1

theorem FiniteHistogram.mem (h : FiniteHistogram m) (z : B) :
    z ∈ occupiedLabels m ↔ 0 < m z := by
  rw [occupiedLabels, dif_pos h.support, Set.Finite.mem_toFinset]
  rfl

theorem FiniteHistogram.power_pos (h : FiniteHistogram m) (q : ℝ) :
    0 < ∑ z ∈ occupiedLabels m, m z ^ q :=
  Finset.sum_pos (fun z hz => rpow_pos_of_pos ((h.mem z).mp hz) q)
    (Finset.nonempty_of_sum_ne_zero (h.total.trans_ne one_ne_zero))

theorem FiniteHistogram.entropy_of_moment (h : FiniteHistogram m) (hq : 1 < q)
    (hbound : ∑ z ∈ occupiedLabels m, normalizedMoment q v n (m z) ≤ C) :
    v * n - log C / (q - 1) ≤ lawRenyi m q := by
  simp only [normalizedMoment, ← Finset.sum_mul] at hbound
  have hp := h.power_pos q
  have he := log_le_log (mul_pos hp (exp_pos _)) hbound
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp] at he
  rw [lawRenyi, if_neg hq.ne', le_div_iff_of_neg (sub_neg.mpr hq), ← neg_sub q 1, mul_neg,
    sub_mul, div_mul_cancel₀ _ (sub_pos.mpr hq).ne']
  linarith only [he]

/-- A single positive tilt bounds Shannon entropy from below. -/
theorem FiniteHistogram.le_shannon (h : FiniteHistogram m) (hq : 1 < q) :
    lawRenyi m q ≤ lawRenyi m 1 := by
  let P := ∑ z ∈ occupiedLabels m, m z ^ q
  have hp : 0 < P := h.power_pos q
  have ht (z : B) (hz : z ∈ occupiedLabels m) :
      (q - 1) * (m z * log (m z)) - m z * log P + m z ≤ m z ^ q / P := by
    have hm := (h.mem z).mp hz
    have he := mul_le_mul_of_nonneg_left
      (add_one_le_exp ((q - 1) * log (m z) - log P)) hm.le
    rw [exp_sub, exp_log hp, ← mul_div_assoc, grid_mass_power hm] at he
    linarith only [he]
  have hsum : ∑ z ∈ occupiedLabels m, m z ^ q / P = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hp.ne'
  have he := Finset.sum_le_sum ht
  rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, h.total, one_mul] at he
  rw [lawRenyi, lawRenyi, if_neg hq.ne', if_pos rfl, div_le_iff_of_neg (sub_neg.mpr hq)]
  change -_ * (1 - q) ≤ log P
  linarith only [he]

theorem liminf_of_linear_bound {f : ℝ → ℝ} (C : ℝ)
    (h : ∀ n : ℝ, 0 < n → v * n - C ≤ f n) :
    (v : EReal) ≤ liminf (fun n : ℝ => ((f n / n : ℝ) : EReal)) atTop := by
  by_contra! hlt
  obtain ⟨w, hw, hw'⟩ := EReal.exists_between_coe_real hlt
  have hgap := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hw')
  have hf := frequently_lt_of_liminf_lt (h := hw)
  have he : ∀ᶠ n : ℝ in atTop, 0 < n ∧ C / n < v - w :=
    (eventually_gt_atTop 0).and ((entropyGap_rate C).eventually (gt_mem_nhds hgap))
  obtain ⟨n, hl, hn, hs⟩ := (hf.and_eventually he).exists
  have hl' := (div_lt_iff₀ hn).mp (EReal.coe_lt_coe_iff.mp hl)
  have hs' := (div_lt_iff₀ hn).mp hs
  linarith only [h n hn, hl', hs']

end JointCap
