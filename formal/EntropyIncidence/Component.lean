import EntropyIncidence.Minorant

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {x y a b q : ℝ} {p w : ι → ℝ}

/-- Apply the tangent at the final mass y to a component of weight a
whose conditional probability in this cell is at most b. -/
theorem component_tangent (hx : 0 ≤ x) (hy : 0 < y) (ha : 0 ≤ a)
    (hu : x ≤ a*b) (hq : 0 ≤ q) :
    x * encode q (-log b) ≤ x * encode q (-log y) + (a*y-x)*exp ((1-q)*(-log y)) := by
  rcases eq_or_lt_of_le hx with he|hx
  · rw [← he, zero_mul, zero_mul, zero_add, sub_zero]
    exact mul_nonneg (mul_nonneg ha hy.le) (exp_pos _).le
  have ha' : 0 < a := by
    rcases eq_or_lt_of_le ha with he|hpos
    · rw [← he, zero_mul] at hu
      exact False.elim (hx.not_ge hu)
    exact hpos
  have ht := charge_tangent (div_nonneg hx.le ha) hy hq
  have hlog := log_le_log (div_pos hx ha') ((div_le_iff₀ ha').mpr (by rwa [mul_comm]))
  have hj := mul_le_mul_of_nonneg_left
    ((encode_strict q).monotone (neg_le_neg hlog)) (div_nonneg hx.le ha)
  have h := mul_le_mul_of_nonneg_left (hj.trans ht) ha
  rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ ha'.ne', ← mul_assoc,
    mul_div_cancel₀ _ ha'.ne', ← mul_assoc, mul_sub, mul_div_cancel₀ _ ha'.ne'] at h

theorem Law.residual (hp : Law p) (hs : ∑ i, w i = a)
    (hl : ∀ i, w i ≤ p i) (i : ι) : p i - w i ≤ 1-a := by
  have hh := Finset.single_le_sum (f := fun j => p j - w j)
    (fun j _ => sub_nonneg.mpr (hl j)) (Finset.mem_univ i)
  rwa [Finset.sum_sub_distrib, hp.sum, hs] at hh

/-- The component need not be disjoint from the remaining mass. -/
theorem Law.component (hp : Law p) (ha : 0 ≤ a)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = a) (hl : ∀ i, w i ≤ p i)
    (hu : ∀ i, w i ≤ a*b) (hq : 0 ≤ q) :
    a * encode q (-log b) + (1-a)*encode q 0 ≤ encode q (renyi q p) := by
  have upper : a ≤ 1 := hs ▸ hp.sum ▸ Finset.sum_le_sum (fun i _ => hl i)
  have cell (i : ι) :
      w i * encode q (-log b) + (p i - w i) * encode q 0 ≤ charge q (p i) := by
    rcases eq_or_lt_of_le (hp.nonneg i) with h0|hpos
    · have he := le_antisymm ((hl i).trans h0.ge) (hw i)
      simp [he, ← h0]
    have h1 := component_tangent (hw i) hpos ha (hu i) hq
    have h2 := component_tangent (sub_nonneg.mpr (hl i)) hpos
      (sub_nonneg.mpr upper) (b := 1)
      (by rw [mul_one]; exact hp.residual hs hl i) hq
    rw [log_one, neg_zero] at h2
    apply le_trans (add_le_add h1 h2)
    unfold charge
    exact le_of_eq (by ring)
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => cell i)
  rwa [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
    hs, hp.sum, ← hp.encode_renyi] at h

end EntropyIncidence
