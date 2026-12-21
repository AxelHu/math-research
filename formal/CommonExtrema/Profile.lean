import CommonExtrema.Step

/-!
# The calibrated mass profile for n nonroot states

The parameter and every cell mass are constructed from scratch. No
existence hypothesis about a solution of the shooting equation is used.
-/

open Finset Set
noncomputable section

namespace CommonExtrema

def total (x : ℕ → ℝ) (k : ℕ) := ∑ j ∈ range k, x j

def area (x : ℕ → ℝ) (k : ℕ) := ∑ j ∈ range k, (x j)^2

def height (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => Real.sqrt ((height r i)^2 + (step r (height r i))^2)

def cellMass (r : ℝ) (i : ℕ) := step r (height r i)

@[simp] theorem total_zero (x : ℕ → ℝ) : total x 0 = 0 := by simp [total]

@[simp] theorem area_zero (x : ℕ → ℝ) : area x 0 = 0 := by simp [area]

theorem total_succ (x : ℕ → ℝ) (k : ℕ) :
    total x (k+1) = total x k + x k := Finset.sum_range_succ x k

theorem area_succ (x : ℕ → ℝ) (k : ℕ) :
    area x (k+1) = area x k + (x k)^2 := Finset.sum_range_succ _ k

theorem area_nonneg (x : ℕ → ℝ) (k : ℕ) : 0 ≤ area x k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem height_nonneg (r : ℝ) (k : ℕ) : 0 ≤ height r k := by
  cases k
  · simp [height]
  · exact Real.sqrt_nonneg _

theorem height_sq (r : ℝ) (k : ℕ) : (height r k)^2 = area (cellMass r) k := by
  induction k with
  | zero => simp [height]
  | succ k ih =>
    rw [height, Real.sq_sqrt (by positivity), ih, area_succ]
    rfl

theorem height_eq (r : ℝ) (k : ℕ) : height r k = Real.sqrt (area (cellMass r) k) := by
  rw [← height_sq, Real.sqrt_sq (height_nonneg r k)]

theorem height_continuous (k : ℕ) : ContinuousOn (fun r => height r k) parameters := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    have hs := step_continuous ih (fun r _ => height_nonneg r k)
    exact ((ih.pow 2).add (hs.pow 2)).sqrt

theorem cellMass_continuous (k : ℕ) :
    ContinuousOn (fun r => cellMass r k) parameters :=
  step_continuous (height_continuous k) (fun r _ => height_nonneg r k)

theorem total_continuous (k : ℕ) :
    ContinuousOn (fun r => total (cellMass r) k) parameters := by
  induction k with
  | zero => simp only [total_zero]; exact continuousOn_const
  | succ k ih =>
    simp only [total_succ]
    exact ih.add (cellMass_continuous k)

theorem cellMass_bounds {r : ℝ} (hr : r ∈ parameters) (k : ℕ) :
    cellMass r k ∈ Icc (1-r) 1 :=
  (step_spec hr (height_nonneg r k)).1

theorem cellMass_zero {r : ℝ} (hr : r ∈ parameters) : cellMass r 0 = 1-r :=
  step_zero hr

theorem height_one (k : ℕ) : height 1 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [height, ih, step_zero (by norm_num [parameters])]
    norm_num

theorem prefix_balance {r : ℝ} (hr : r ∈ parameters) (k : ℕ) :
    total (cellMass r) k - area (cellMass r) k = r * height r k := by
  induction k with
  | zero => simp [height]
  | succ k ih =>
    have h := step_balance hr (height_nonneg r k)
    rw [total_succ, area_succ, height]
    unfold cellMass at *
    linarith only [ih, h]

def difference (n : ℕ) (r : ℝ) := total (cellMass r) n + Real.sqrt (1 - r^2/4) - 1

theorem difference_one (n : ℕ) : difference n 1 < 0 := by
  have h : total (cellMass 1) n = 0 := by
    simp [total, cellMass, height_one, step_zero (show (1:ℝ) ∈ parameters by
      norm_num [parameters])]
  rw [difference, h, zero_add, sub_neg]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem difference_half {n : ℕ} (hn : 0 < n) : 0 < difference n (1/2) := by
  have hr : (1/2 : ℝ) ∈ parameters := by norm_num [parameters]
  have ht : 1 - 1/2 ≤ total (cellMass (1/2)) n := by
    rw [← cellMass_zero hr]
    exact Finset.single_le_sum (f := cellMass (1/2))
      (fun i _ => le_trans (by norm_num) (cellMass_bounds hr i).1)
      (Finset.mem_range.mpr hn)
  have hs := Real.sq_sqrt (show 0 ≤ 1 - (1/2 : ℝ)^2/4 by norm_num)
  unfold difference
  nlinarith [Real.sqrt_nonneg (1 - (1/2 : ℝ)^2/4)]

theorem calibrated_exists {n : ℕ} (hn : 0 < n) :
    ∃ r ∈ parameters, difference n r = 0 := by
  have hc : ContinuousOn (difference n) parameters :=
    ((total_continuous n).add ((continuousOn_const.sub
      ((continuousOn_id.pow 2).div_const (4:ℝ))).sqrt)).sub continuousOn_const
  exact intermediate_value_Icc' (by norm_num : (1/2 : ℝ) ≤ 1) hc
    (show (0:ℝ) ∈ Icc (difference n 1) (difference n (1/2)) from
      ⟨(difference_one n).le, (difference_half hn).le⟩)

def rate (n : ℕ) : ℝ := if h : 0 < n then (calibrated_exists h).choose else 0

def critical (n : ℕ) : ℝ := rate n ^ 2 / 4

def criticalMass (n : ℕ) : ℕ → ℝ := cellMass (rate n)

theorem rate_spec {n : ℕ} (hn : 0 < n) :
    rate n ∈ parameters ∧ difference n (rate n) = 0 := by
  rw [rate, dif_pos hn]
  exact (calibrated_exists hn).choose_spec

theorem rate_lt_one {n : ℕ} (hn : 0 < n) : rate n < 1 := by
  rcases (rate_spec hn).1.2.eq_or_lt with he | hl
  · exact False.elim ((difference_one n).ne (he ▸ (rate_spec hn).2))
  · exact hl

theorem criticalMass_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < criticalMass n k :=
  lt_of_lt_of_le (sub_pos.mpr (rate_lt_one hn)) (cellMass_bounds (rate_spec hn).1 k).1

theorem critical_lt_quarter {n : ℕ} (hn : 0 < n) : critical n < 1/4 := by
  unfold critical
  nlinarith [(rate_spec hn).1.1, rate_lt_one hn]

theorem critical_total {n : ℕ} (hn : 0 < n) :
    total (criticalMass n) n + Real.sqrt (1 - critical n) = 1 :=
  sub_eq_zero.mp (rate_spec hn).2

theorem critical_total_lt {n : ℕ} (hn : 0 < n) : total (criticalMass n) n < 1/4 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 - critical n by linarith [critical_lt_quarter hn])
  nlinarith [critical_total hn, critical_lt_quarter hn, Real.sqrt_nonneg (1 - critical n)]

end CommonExtrema
