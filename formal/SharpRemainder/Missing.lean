import SharpRemainder.Coefficients

/-! Alternating bounds for the missing probability at a largest atom. -/

noncomputable section
namespace SharpRemainder.Law

variable {a ζ u : ℝ} {xs : List ℝ}

theorem exp_two (hz : 0 ≤ ζ) : 1 + ζ + ζ^2/2 ≤ Real.exp ζ := by
  have h := Real.sum_le_exp_of_nonneg hz 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_neg_two (hz : 0 ≤ ζ) : Real.exp (-ζ) ≤ 1 - ζ + ζ^2/2 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hp : 0 ≤ 1-ζ+ζ^2/2 := by nlinarith [sq_nonneg (ζ-1)]
  linarith [mul_le_mul_of_nonneg_right (exp_two hz) hp, sq_nonneg (ζ^2)]

theorem gen_neg (hz : 0 ≤ ζ) (h : bound a xs) (hu : u ≤ 0) (hv : -1 ≤ a*u) :
    0 ≤ gen u ζ xs ∧ 1 + total ζ xs*u ≤ gen u ζ xs ∧
      gen u ζ xs ≤ 1 + total ζ xs*u + pair ζ xs*u^2 := by
  induction xs with
  | nil =>
    simp only [gen,total,pair]
    have hg := exp_neg_two (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hz hu))
    rw [neg_neg] at hg
    exact ⟨(Real.exp_pos _).le, by linarith [Real.add_one_le_exp (ζ*u)], by linarith⟩
  | cons x xs ih =>
    have hh := ih h.tail
    have hf : 0 ≤ 1+x*u := by linarith [mul_le_mul_of_nonpos_right h.head.2 hu]
    rw [gen, total, pair]
    refine ⟨mul_nonneg hf hh.1, ?_, ?_⟩
    · have ht := mul_nonneg (mul_nonneg h.head.1 (total_nn hz h.tail)) (sq_nonneg u)
      linarith [mul_le_mul_of_nonneg_left hh.2.1 hf]
    · have ht := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (pair_nn hz h.tail) (sq_nonneg u)) (mul_nonpos_of_nonneg_of_nonpos h.head.1 hu)
      linarith [mul_le_mul_of_nonneg_left hh.2.2 hf]

theorem gen_neg_at_leader (ha : 0 < a) (hz : 0 ≤ ζ) (h : bound a xs) :
    0 ≤ gen (-1/a) ζ xs ∧ 1 - total ζ xs/a ≤ gen (-1/a) ζ xs ∧
      2*first (total ζ xs/a) (gen (-1/a) ζ xs) ≤ pair ζ xs/a^2 := by
  have hg := gen_neg hz h (show -1/a ≤ 0 by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) ha.le)
    (by field_simp; linarith)
  obtain ⟨hn, hl, hr⟩ := hg
  refine ⟨hn, ?_, ?_⟩
  · convert hl using 1
    ring
  · unfold first
    rw [show total ζ xs * (-1/a) = -(total ζ xs/a) by ring,
      show pair ζ xs * (-1/a)^2 = pair ζ xs/a^2 by ring] at hr
    linarith

end SharpRemainder.Law
