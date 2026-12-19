import SmoothImages.Envelope

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

/-- On a finite support of positive masses, every real order away from one
is covered by the same formula, including zero. -/
def renyi (q : ℝ) (p : ι → ℝ) : ℝ :=
  log (∑ i, p i ^ q) / (1 - q)

variable {p : ι → ℝ} {V q : ℝ}

theorem moment_ge_one (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (u : ℝ) :
    1 ≤ moment p u := by
  have hl : (∑ i, p i * (u * (-log (p i) - entropy p) + 1)) = 1 := by
    calc
      _ = ∑ i, (u * (-(p i * log (p i)) - p i * entropy p) + p i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib, ← Finset.sum_mul, hs, one_mul, entropy]
        ring
  rw [← hl]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (add_one_le_exp _) (hp i).le

theorem log_moment (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (q : ℝ) :
    log (moment p (1 - q)) =
      log (∑ i, p i ^ q) - (1 - q) * entropy p := by
  have he : moment p (1 - q) * exp ((1 - q) * entropy p) = ∑ i, p i ^ q := by
    rw [moment, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.rpow_def_of_pos (hp i), mul_assoc, ← exp_add]
    calc
      _ = exp (log (p i)) * exp ((1 - q) * (-log (p i) - entropy p) +
              (1 - q) * entropy p) := by rw [Real.exp_log (hp i)]
      _ = _ := by
        rw [← exp_add]
        congr 1
        ring
  rw [← he, log_mul (zero_lt_one.trans_le (moment_ge_one hp hs _)).ne'
    (exp_pos _).ne', log_exp]
  ring

theorem renyi_moment (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hc : Concentrated p V) (hq : q ≠ 1) :
    0 ≤ (1 - q) * (renyi q p - entropy p) ∧
    (1 - q) * (renyi q p - entropy p) ≤ V * (1 - q) ^ 2 := by
  rw [renyi, mul_sub, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hq)), ← log_moment hp hs]
  have hl := moment_ge_one hp hs (1 - q)
  have hu := log_le_log (zero_lt_one.trans_le hl) (hc (1 - q))
  rw [log_exp] at hu
  exact ⟨log_nonneg hl, hu⟩

/-- The left inequality includes the uniform support-count estimate at zero. -/
theorem renyi_left (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hc : Concentrated p V) (hq : q < 1) :
    entropy p ≤ renyi q p ∧ renyi q p ≤ entropy p + V * (1 - q) := by
  obtain ⟨hl, hu⟩ := renyi_moment hp hs hc hq.ne
  have hx := sub_pos.mpr hq
  constructor
  · exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hx).mp hl)
  · apply (mul_le_mul_iff_right₀ hx).mp
    linarith

theorem renyi_right (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hc : Concentrated p V) (hq : 1 < q) :
    entropy p - V * (q - 1) ≤ renyi q p ∧ renyi q p ≤ entropy p := by
  obtain ⟨hl, hu⟩ := renyi_moment hp hs hc hq.ne'
  have hx := sub_pos.mpr hq
  constructor <;> apply (mul_le_mul_iff_right₀ hx).mp <;> linarith

end SmoothImages
