import LabelledTrees.TiltedMoments

/-!
# A lower bound on the actual critical spine probability

The test is localized by untwisting only on a prescribed open
population window. The result is uniform in n once that window
and the diverging scale have been fixed.
-/

namespace LabelledTrees

open Filter Topology Set Polynomial

noncomputable section

/-- Total population is one more than the off-spine count j. -/
def windowProbability (M n : ℕ) (K a b : ℝ) : ℝ :=
  others M (1 / M) n (fun j ↦ if scaledCount M n K j ∈ Ioo a b then 1 else 0)

private theorem test_majorant {P : ℝ[X]} {B a b K u : ℝ} (hB : 0 < B)
    (hp : ∀ x ∈ Icc (0 : ℝ) 1, P.eval x ≤ B ∧
      (x ∉ Ioo (Real.exp (-b)) (Real.exp (-a)) → P.eval x ≤ 1))
    (hu : 0 ≤ u) (hk : 0 ≤ K) :
    Real.exp ((K - 1) * u) * P.eval (Real.exp (-u)) ≤
      Real.exp ((K - 1) * u) + (B * Real.exp (K * b)) *
        (if u ∈ Ioo a b then 1 else 0) := by
  obtain ⟨hb, h⟩ := hp (Real.exp (-u))
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  by_cases ht : u ∈ Ioo a b
  · rw [if_pos ht, mul_one]
    have he := Real.exp_le_exp.mpr (show (K - 1) * u ≤ K * b by
      nlinarith [mul_le_mul_of_nonneg_left ht.2.le hk])
    refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
    rw [mul_comm _ B]
    exact (mul_le_mul_of_nonneg_left he hB.le).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  · rw [if_neg ht, mul_zero, add_zero]
    apply mul_le_of_le_one_right (Real.exp_pos _).le
    apply h
    exact fun h' ↦ ht ⟨neg_lt_neg_iff.mp (Real.exp_lt_exp.mp h'.2),
      neg_lt_neg_iff.mp (Real.exp_lt_exp.mp h'.1)⟩

private theorem test_bound {M n : ℕ} {P : ℝ[X]} {B a b K : ℝ} (hM : 2 ≤ M)
    (hB : 0 < B) (hp : ∀ x ∈ Icc (0 : ℝ) 1, P.eval x ≤ B ∧
      (x ∉ Ioo (Real.exp (-b)) (Real.exp (-a)) → P.eval x ≤ 1)) (hk : 0 < K) :
    tiltedMean M n K P - tiltedMean M n K 1 ≤
      B * Real.exp (K * b) * windowProbability M n K a b / K ^ 2 := by
  have ha := varianceHalf_pos hM
  have hu (j : ℕ) : 0 ≤ scaledCount M n K j := by unfold scaledCount; positivity
  have hh := others_mono (n := n) hM (fun j ↦ test_majorant hB hp (hu j) hk.le)
  rw [others_add, others_mul M _ (B * Real.exp (K * b))] at hh
  simp only [tiltedMean, eval_one, mul_one, ← sub_div, windowProbability]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr hh) (sq_nonneg _)

/-- The probability of any open window inside the positive axis
at scale anK is at least a positive multiple of K² exp(-bK). -/
theorem critical_window {M : ℕ} {K : ℕ → ℝ} {a b : ℝ} (hM : 2 ≤ M)
    (ha : 0 < a) (hab : a < b) (hK : Tendsto K atTop atTop)
    (hsmall : Tendsto (fun n ↦ K n ^ 2 / (n : ℝ)) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c * K n ^ 2 * Real.exp (-(K n * b)) ≤ windowProbability M n (K n) a b := by
  obtain ⟨P, B, hB, hm, hp⟩ := polynomial_window (Real.exp_pos (-b)).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)) (Real.exp_lt_exp.mpr (neg_lt_neg hab))
  have hone : squareMean 1 = 1 := by
    simp [squareMean, sectionMean]
  have ht := (polynomial_tilt hM hK hsmall P).sub (polynomial_tilt hM hK hsmall 1)
  rw [hone] at ht
  let d := (squareMean P - 1) / 2
  have hd : 0 < d := by unfold d; linarith
  refine ⟨d / B, by positivity, ?_⟩
  filter_upwards [hK.eventually (eventually_gt_atTop 0),
    ht.eventually_const_lt (show d < squareMean P - 1 by unfold d; linarith)] with n hn h
  have hi := (le_of_lt h).trans (test_bound hM hB hp hn)
  have he : 0 < Real.exp (K n * b) := Real.exp_pos _
  rw [Real.exp_neg]
  field_simp
  apply (le_div_iff₀ (by positivity : 0 < (K n)^2)).mp hi |>.trans
  exact le_of_eq (by ring)

end

end LabelledTrees
