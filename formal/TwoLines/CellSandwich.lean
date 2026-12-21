import TwoLines.CellWindows

/-!
# Two-sided mass control on a single sequence of radii

A fixed number of further digits makes the larger comparison window
fit inside the smaller one. The number of digits is uniform in the
base point and in the depth.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology

theorem window_mono (z : ℂ) {r s : ℝ} (h : r ≤ s) : window z r ⊆ window z s :=
  fun _ hy => (show maxDist z _ ≤ r from hy).trans h

variable (N : ℕ) [NeZero N]

theorem costScale_tail (n k : ℕ) (x : ℝ) :
    Real.exp (-costSum N (n+k) x) ≤ (4 * eps N)^k * Real.exp (-costSum N n x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : costSum N (n + k.succ) x =
        costSum N (n+k) x + logCost N ((shift N)^[n+k] x) :=
      birkhoffSum_succ _ _ _ _
    rw [he, neg_add, Real.exp_add, logCost, neg_neg, Real.exp_log (branchScale_pos N _),
      pow_succ, mul_right_comm _ (4 * eps N)]
    exact mul_le_mul ih (branchScale_upper N _) (branchScale_pos N _).le
      ((Real.exp_pos _).le.trans ih)

theorem scaleRatio_tendsto :
    Tendsto (fun n : ℕ => (4 * eps N)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (by norm_num) (eps_pos N).le) (by linarith [eps_le N])

theorem innerRadius_tendsto (x : ℝ) :
    Tendsto (fun n => innerRadius N n x) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => eps N / 16 * (4 * eps N)^n) atTop (𝓝 0) := by
    simpa using (scaleRatio_tendsto N).const_mul (eps N / 16)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · exact fun n => (innerRadius_pos N n x).le
  · intro n
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (eps_pos N).le (by norm_num))
    simpa only [zero_add, costSum_zero, neg_zero, Real.exp_zero, mul_one]
      using costScale_tail N 0 n x

theorem innerRadius_lt_one (n : ℕ) (x : ℝ) : innerRadius N n x < 1 := by
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (costSum_nonneg N n x))
  exact (mul_le_of_le_one_right (div_nonneg (eps_pos N).le (by norm_num)) h).trans_lt
    (by linarith [eps_le N])

theorem scale_lag :
    ∃ k : ℕ, 0 < k ∧ 1088 * (4 * eps N)^k ≤ eps N / 16 := by
  have ht : Tendsto (fun k : ℕ => 1088 * (4 * eps N)^k) atTop (𝓝 0) := by
    simpa using (scaleRatio_tendsto N).const_mul 1088
  obtain ⟨k, hk, hs⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (div_pos (eps_pos N) (by norm_num : (0:ℝ) < 16))))).exists
  exact ⟨k, hk, hs.le⟩

theorem cell_sandwich :
    ∃ k : ℕ, ∀ x ∈ Ico (0:ℝ) 1, ∀ n : ℕ,
      (radix N)⁻¹ ^ (n+k) ≤ (law N).real (window (code N x) (innerRadius N n x)) ∧
      (law N).real (window (code N x) (innerRadius N n x)) ≤ (radix N)⁻¹ ^ n := by
  obtain ⟨k, hk, hs⟩ := scale_lag N
  refine ⟨k, fun x hx n => ⟨?_, cell_mass_upper N n x⟩⟩
  apply (cell_mass_lower N (show 0 < n+k by omega) hx).trans
  refine measureReal_mono ?_
  apply window_mono
  calc
    _ ≤ 1088 * ((4 * eps N)^k * Real.exp (-costSum N n x)) :=
      mul_le_mul_of_nonneg_left (costScale_tail N n k x) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

theorem innerRadius_log_limit {x : ℝ}
    (h : Tendsto (fun n : ℕ => costSum N n x / n) atTop (𝓝 (lyapunov N))) :
    Tendsto (fun n : ℕ => -Real.log (innerRadius N n x) / n) atTop
      (𝓝 (lyapunov N)) := by
  have he := h.sub (tendsto_natCast_atTop_atTop.const_div_atTop (Real.log (eps N / 16)))
  rw [sub_zero] at he
  apply he.congr'
  refine Eventually.of_forall fun n => ?_
  change costSum N n x / n - Real.log (eps N / 16) / n =
    -Real.log (innerRadius N n x) / n
  rw [innerRadius, Real.log_mul (div_pos (eps_pos N) (by norm_num)).ne'
    (Real.exp_pos _).ne', Real.log_exp]
  ring

end
end TwoLines
