import CoordinateLaws.WorstOrder

/-! For a nonconstant multiplicity vector the tangent comparison is
strict away from its base point. Thus every maximizing order is active. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real
variable {ι : Type*} [Fintype ι]

def Unequal (c : ι → ℕ) := ∃ i j, c i < c j

theorem exp_strict {x y : ℝ} (h : x ≠ y) : exp x * (1 + y - x) < exp y := by
  calc
    _ = exp x * ((y - x) + 1) := by ring
    _ < exp x * exp (y - x) :=
      mul_lt_mul_of_pos_left (add_one_lt_exp (sub_ne_zero.mpr h.symm)) (exp_pos _)
    _ = _ := by rw [← exp_add]; ring_nf

theorem exponent_ne {c : ι → ℕ} (hc : ∀ i, 0 < c i) (hu : Unequal c)
    (d : ι → ℕ) (L : ℝ) {q t : ℝ} (hne : q ≠ t) :
    ∃ i, exponent c d L q i ≠ exponent c d L t i := by
  obtain ⟨i, j, hlt⟩ := hu
  have hlog := log_lt_log (Nat.cast_pos.mpr (hc i)) (Nat.cast_lt.mpr hlt)
  by_contra! h
  have hi := h i
  have hj := h j
  unfold exponent at hi hj
  apply mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hlog.ne)
  linarith only [hi, hj]

theorem tangent_strict {c : ι → ℕ} (hc : ∀ i, 0 < c i) (hu : Unequal c)
    (d : ι → ℕ) (L : ℝ) {q t : ℝ} (hne : q ≠ t) :
    testSum c d L q + slopeSum c d L q * (t - q) < testSum c d L t := by
  have he (i : ι) :
      exp (exponent c d L q i) +
        exp (exponent c d L q i) * (log (c i : ℝ) - meanLog d - L) * (t - q) =
      exp (exponent c d L q i) * (1 + exponent c d L t i - exponent c d L q i) := by
    unfold exponent logValue
    ring
  rw [testSum, slopeSum, sum_mul, ← sum_add_distrib, testSum]
  obtain ⟨i, hi⟩ := exponent_ne hc hu d L hne
  exact sum_lt_sum (fun j _ => (he j).trans_le (tangent _ _))
    ⟨i, mem_univ i, (he i).trans_lt (exp_strict hi)⟩

variable [Nonempty ι]

theorem gap_strict {c : ι → ℕ} (hc : ∀ i, 0 < c i) (hu : Unequal c)
    (d : ι → ℕ) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (hne : q ≠ t)
    (h : 0 ≤ slopeSum c d (gap c d q) q * (t - q)) : gap c d q < gap c d t := by
  let L := gap c d q
  have hs := tangent_strict hc hu d L hne
  have h₁ : 1 < testSum c d L t :=
    ((testSum_at_gap c d hq).symm.trans_le (le_add_of_nonneg_right h)).trans_lt hs
  rw [testSum_eq, lt_div_iff₀ (exp_pos _), one_mul,
    ← lt_log_iff_exp_lt (moment_pos t c), logValue] at h₁
  change L < gap c d t
  rw [gap, pressure, score_eq, ← sub_div, lt_div_iff₀ (by positivity : 0 < 1 + t)]
  linarith only [h₁]

theorem strictly_dominated {q : ℝ} (hq : 0 ≤ q) {c : ι → ℕ}
    (hc : ∀ i, 0 < c i) (hu : Unequal c) (hn : ¬Critical c q) :
    ∃ t ∈ vertices c, loss c q < loss c t := by
  obtain ⟨k, _, hd⟩ := finite_maximum hq hc
  let d := candidate q c k
  rcases le_or_gt (slopeSum c d (gap c d q) q) 0 with hs | hs
  · obtain ⟨t, htq, ht, htd⟩ := left_vertex hq hd
    refine ⟨t, mem_vertices.mpr ht, ?_⟩
    rw [loss_at_max hd, loss_at_max htd]
    exact gap_strict hc hu d hq ht.1 (fun h => hn (h.symm ▸ ht))
      (mul_nonneg_of_nonpos_of_nonpos hs (sub_nonpos.mpr htq))
  · obtain ⟨t, hqt, ht, htd⟩ :=
      right_vertex hq hd (positive_slope hq hc hd.1 hs)
    refine ⟨t, mem_vertices.mpr ht, ?_⟩
    rw [loss_at_max hd, loss_at_max htd]
    exact gap_strict hc hu d hq ht.1 (fun h => hn (h.symm ▸ ht))
      (mul_nonneg hs.le (sub_nonneg.mpr hqt))

end CoordinateLaws.Optimal
