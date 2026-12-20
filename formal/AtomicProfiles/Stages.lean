import AtomicProfiles.Count

/-! The volume bound specialized to a doubling number of samples per stage. -/

noncomputable section
namespace AtomicProfiles
open Finset Real

abbrev Positions (d J : ℕ) := Σ j : Fin J, Fin (d * 2^(j.val))

variable {d J : ℕ}

def stageIndex (i : Positions d J) : ℕ := i.1.val

def occurrences (w : Positions d J → Letter) (j : ℕ) : ℕ :=
  if hj : j < J then
    #{i : Fin (d * 2^j) | w ⟨⟨j,hj⟩,i⟩ ≠ 0}
  else 0

lemma cost_occurrences (w : Positions d J → Letter) :
    totalCost stageIndex w = ∑ j ∈ range J, (j+1) * occurrences w j := by
  rw [totalCost, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [occurrences, dif_pos j.isLt, card_filter, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [stageIndex,unitCost]
  by_cases h : w ⟨j,i⟩ = 0
  · simp [h]
  · simp [h]

lemma stage_factor (d j : ℕ) :
    ((d*2^j : ℕ) : ℝ) * factor j ≤
      (d:ℝ)*(1/8:ℝ)^j - (d:ℝ)*(1/8:ℝ)^(j+1) := by
  rw [factor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, pow_succ]
  have he : (2:ℝ)^j * 16⁻¹^j = (1/8:ℝ)^j := by rw [← mul_pow]; norm_num
  have ht : 0 ≤ (d:ℝ) * (1/8:ℝ)^j := by positivity
  linarith only [congrArg (fun r : ℝ => (d:ℝ) * r) he,ht]

lemma stage_sum (d J : ℕ) : ∑ i : Positions d J, factor (stageIndex i) ≤ d := by
  rw [Fintype.sum_sigma]
  simp only [stageIndex, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((d*2^j : ℕ) : ℝ) * factor j)]
  have h := sum_le_sum (s := range J) (fun j _ => stage_factor d j)
  rw [sum_range_sub' (fun j => (d:ℝ)*(1/8:ℝ)^j), pow_zero, mul_one] at h
  exact h.trans (sub_le_self _ (by positivity))

theorem short_count {M : ℕ} (hM : 0 < M)
    (A : Finset (Positions d J → Letter))
    (hA : ∀ w ∈ A, ∑ j ∈ range J, rate M j * occurrences w j < 1) :
    (A.card : ℝ) ≤ 16^M * exp d := by
  have h (w) (hw : w ∈ A) : totalCost stageIndex w ≤ M := by
    rw [cost_occurrences]
    exact (short_prefix hM (hA w hw)).le
  apply (count_bound stageIndex A h).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (stage_sum _ _)) (by positivity)

end AtomicProfiles
