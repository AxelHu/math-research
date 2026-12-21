import CommonExtrema.Comparison

/-!
# Identifying the shooting parameter

The solution produced by the intermediate value theorem is unique.
This also identifies the first nontrivial value with one fifth.
-/

open Set Finset
noncomputable section

namespace CommonExtrema

theorem step_mono {r s t : ℝ} (hr : r ∈ parameters) (hs : 0 ≤ s) (hst : s ≤ t) :
    step r s ≤ step r t := by
  have hleft := step_spec hr hs
  have hright := step_spec hr (hs.trans hst)
  have hcmp : equation r t (step r s) ≤ equation r s (step r s) := by
    have hr0 : 0 ≤ r := by linarith [hr.1]
    exact sub_le_sub_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst (by positivity))
        (sub_nonneg.mpr hleft.1.2)) _
  by_contra! hlt
  have h := equation_strict hr (hs.trans hst) hright.1 hleft.1 hlt
  exact (h.trans_le hcmp).ne (hright.2.trans hleft.2.symm)

theorem cellMass_mono {r : ℝ} (hr : r ∈ parameters) : Monotone (cellMass r) := by
  apply monotone_nat_of_le_succ
  intro k
  apply step_mono hr (height_nonneg r k)
  rw [height]
  exact (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (step r (height r k))]))

theorem small_calibrated {n : ℕ} {r : ℝ} (hr : r ∈ parameters) (he : difference n r = 0) :
    total (cellMass r) n < 1/4 := by
  have hr2 : r^2 ≤ 1 := by nlinarith [hr.1,hr.2]
  have hs := Real.sq_sqrt (show 0 ≤ 1 - r^2/4 by linarith)
  unfold difference at he
  nlinarith [Real.sqrt_nonneg (1-r^2/4)]

theorem calibration_order {n : ℕ} {r r' : ℝ} (hr : r ∈ parameters)
    (hr' : r' ∈ parameters) (he : difference n r = 0) (he' : difference n r' = 0) :
    r ≤ r' := by
  by_contra! hlt
  have htest : PrefixTest r (cellMass r') n := by
    intro i _
    rw [prefix_balance hr', ← height_eq]
    exact mul_le_mul_of_nonneg_right hlt.le (height_nonneg _ _)
  have hy : ∀ i < n, 0 < cellMass r' i :=
    fun i _ => lt_of_lt_of_le (sub_pos.mpr (hlt.trans_le hr.2)) (cellMass_bounds hr' i).1
  have hle := ordered_dominates hr hy (fun i _ j hj => cellMass_mono hr' hj.le)
    (small_calibrated hr' he') htest
  have hsum : total (cellMass r) n ≤ total (cellMass r') n :=
    Finset.sum_le_sum fun i hi => hle i (Finset.mem_range.mp hi)
  have hs : Real.sqrt (1-r^2/4) < Real.sqrt (1-r'^2/4) := by
    exact Real.sqrt_lt_sqrt (by nlinarith [hr.1,hr.2]) (by nlinarith [hr'.1])
  unfold difference at he he'
  linarith only [hs,he,he',hsum]

theorem rate_unique {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ∈ parameters)
    (he : difference n r = 0) : rate n = r :=
  le_antisymm (calibration_order (rate_spec hn).1 hr (rate_spec hn).2 he)
    (calibration_order hr (rate_spec hn).1 he (rate_spec hn).2)

theorem critical_one : critical 1 = 1 / 5 := by
  have h := rate_spec (n := 1) (by decide)
  have hs := Real.sq_sqrt (show 0 ≤ 1 - rate 1 ^ 2 / 4 by
    nlinarith [h.1.1, h.1.2])
  have he := h.2
  rw [difference, show 1 = 0+1 from rfl, total_succ, total_zero, cellMass_zero h.1] at he
  have hh : Real.sqrt (1 - rate 1 ^ 2 / 4) = rate 1 := by linarith
  rw [hh] at hs
  unfold critical
  linarith

/-- The exact recurrence in the notation of the manuscript. -/
theorem threshold_equation {n : ℕ} (hn : 0 < n) (i : ℕ) :
    let r := rate n
    let x := criticalMass n i
    x * (r^2 - (1-x)^2) / (2*r*(1-x)) =
      Real.sqrt (area (criticalMass n) i) := by
  let r := rate n
  let x := criticalMass n i
  have hr : r ∈ parameters := (rate_spec hn).1
  have hs := step_spec hr (height_nonneg r i)
  have h0 : 0 < r := by linarith [hr.1]
  have he : equation r (height r i) x = 0 := hs.2
  have hx : x < 1 := by
    refine lt_of_le_of_ne hs.1.2 ?_
    intro hx1
    rw [hx1] at he
    simp [equation, h0.ne'] at he
  change x * (r^2 - (1-x)^2) / (2*r*(1-x)) =
    Real.sqrt (area (cellMass r) i)
  have hx0 : 0 < 1 - x := sub_pos.mpr hx
  rw [← height_eq, div_eq_iff (by positivity : 2*r*(1-x) ≠ 0)]
  unfold equation at he
  linarith only [he]

end CommonExtrema
