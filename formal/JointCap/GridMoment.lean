import JointCap.Grid
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The finite-order pressure of the grid charge. We sum only over occupied
cells, so that the zeroth power counts the support exactly. -/

noncomputable section

open Real

namespace JointCap

variable {V Y B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {a : Family V} {Q : V →L[ℝ] Y} {R n J v T q : ℝ}
  {k : a.I → B} {c : a.I → ℝ}

def gridPower (a : Family V) (k : a.I → B) (q : ℝ) : ℝ :=
  ∑ b ∈ gridCells a k Finset.univ, gridMass a k b ^ q

def gridRenyi (a : Family V) (k : a.I → B) (q : ℝ) : ℝ :=
  if q = 1 then gridEntropy a k else log (gridPower a k q) / (1 - q)

def blockMoment (a : Family V) (c : a.I → ℝ) (q v : ℝ) : ℝ :=
  ∑ i, a.p i * exp ((q - 1) * (v * a.duration i + log (a.p i / c i)))

def blockPressure (a : Family V) (c : a.I → ℝ) (q v : ℝ) : ℝ :=
  if q = 1 then ∑ i, a.p i * (v * a.duration i + log (a.p i / c i))
  else log (blockMoment a c q v) / (q - 1)

theorem blockMoment_pos (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (c : a.I → ℝ) (q v : ℝ) : 0 < blockMoment a c q v :=
  Finset.sum_pos (fun i _ => mul_pos (hp i) (exp_pos _))
    (Finset.nonempty_of_sum_ne_zero (htotal.trans_ne one_ne_zero))

theorem gridPower_pos (k : a.I → B) (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (q : ℝ) : 0 < gridPower a k q :=
  Finset.sum_pos (fun _ hb => rpow_pos_of_pos (gridMass_pos_of_mem hp hb) q)
    (Finset.nonempty_of_sum_ne_zero ((gridMass_total k htotal).trans_ne one_ne_zero))

theorem gridPower_zero (a : Family V) (k : a.I → B) :
    gridPower a k 0 = ((gridCells a k Finset.univ).card : ℝ) := by
  simp [gridPower]

theorem gridPower_one (k : a.I → B) (htotal : ∑ i, a.p i = 1) :
    gridPower a k 1 = 1 := by
  simpa [gridPower] using gridMass_total k htotal

theorem grid_mass_power {h : ℝ} (hh : 0 < h) (q : ℝ) :
    h * exp ((q - 1) * log h) = h ^ q := by
  rw [rpow_def_of_pos hh]
  conv_lhs => lhs; rw [← exp_log hh]
  rw [← exp_add]
  congr 1
  ring

theorem grid_moment_zero (k : a.I → B) (hp : ∀ i, 0 < a.p i) (hJ : 0 < J) (q : ℝ) :
    blockMoment a (gridCharge a k J) q 0 = exp ((q - 1) * log J) * gridPower a k q := by
  let f := fun b => exp ((q - 1) * log (gridMass a k b))
  calc
    _ = exp ((q - 1) * log J) * ∑ i, a.p i * f (k i) := by
      rw [blockMoment, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [zero_mul, zero_add, grid_log_ratio k hp hJ, mul_add, exp_add, mul_left_comm]
    _ = _ := by
      rw [grid_integral a k f, gridPower]
      congr 1
      exact Finset.sum_congr rfl fun _ hb => grid_mass_power (gridMass_pos_of_mem hp hb) q

theorem grid_pressure_zero (k : a.I → B) (hp : ∀ i, 0 < a.p i)
    (htotal : ∑ i, a.p i = 1) (hJ : 0 < J) (q : ℝ) :
    blockPressure a (gridCharge a k J) q 0 = log J - gridRenyi a k q := by
  by_cases hq : q = 1
  · simp only [blockPressure, gridRenyi, if_pos hq]
    simpa only [zero_mul, zero_add] using grid_mean k hp htotal hJ 0
  · rw [blockPressure, gridRenyi, if_neg hq, if_neg hq, grid_moment_zero k hp hJ q,
      log_mul (exp_pos _).ne' (gridPower_pos k hp htotal q).ne', log_exp, add_div,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hq), ← neg_sub q 1, div_neg, sub_neg_eq_add]

theorem signed_log_div_le {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ≠ 0) (h : t * x ≤ t * y) : log x / t ≤ log y / t := by
  rcases lt_or_gt_of_ne ht with ht' | ht'
  · rw [div_le_iff_of_neg ht', div_mul_cancel₀ _ ht]
    exact log_le_log hy ((mul_le_mul_left_of_neg ht').mp h)
  · exact (div_le_div_iff_of_pos_right ht').mpr
      (log_le_log hx ((mul_le_mul_iff_right₀ ht').mp h))

theorem signed_exp_le {x y : ℝ} (t : ℝ) (h : x ≤ y) :
    t * exp (t * x) ≤ t * exp (t * y) := by
  rcases le_total 0 t with ht | ht
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)) ht
  · exact mul_le_mul_of_nonpos_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h ht)) ht

theorem blockMoment_shift (hp : ∀ i, 0 < a.p i) (c : a.I → ℝ) (q : ℝ)
    {d x y : ℝ} (h : ∀ i, d + x * a.duration i ≤ y * a.duration i) :
    (q - 1) * (exp ((q - 1) * d) * blockMoment a c q x) ≤
      (q - 1) * blockMoment a c q y := by
  simp only [blockMoment, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (exp _), ← exp_add, ← mul_add, mul_left_comm (q - 1) (a.p i),
    mul_left_comm (q - 1) (a.p i)]
  apply mul_le_mul_of_nonneg_left _ (hp i).le
  apply signed_exp_le
  rw [← add_assoc]
  exact add_le_add_left (h i) _

/-- Both one-sided slope bounds follow by exchanging the two times. -/
theorem blockPressure_shift (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (c : a.I → ℝ) (q : ℝ) {d x y : ℝ}
    (h : ∀ i, d + x * a.duration i ≤ y * a.duration i) :
    d + blockPressure a c q x ≤ blockPressure a c q y := by
  by_cases hq : q = 1
  · simp only [blockPressure, if_pos hq]
    calc
      _ = ∑ i, a.p i * (d + (x * a.duration i + log (a.p i / c i))) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, htotal, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hp i).le
        rw [← add_assoc]
        exact add_le_add_left (h i) _
  · simp only [blockPressure, if_neg hq]
    have hx := blockMoment_pos hp htotal c q x
    have ht := sub_ne_zero.mpr hq
    have hh := signed_log_div_le (mul_pos (exp_pos _) hx) (blockMoment_pos hp htotal c q y)
      ht (blockMoment_shift hp c q h)
    rwa [log_mul (exp_pos _).ne' hx.ne', log_exp, add_div, mul_div_cancel_left₀ d ht] at hh

theorem grid_pressure_le (k : a.I → B) (hp : ∀ i, 0 < a.p i)
    (htotal : ∑ i, a.p i = 1) (hJ : 0 < J) (htime : ∀ i, a.duration i ≤ T)
    (hv : 0 ≤ v) (q : ℝ) :
    blockPressure a (gridCharge a k J) q v ≤ v * T + log J - gridRenyi a k q := by
  have h := blockPressure_shift hp htotal (gridCharge a k J) q
    (d := -(v * T)) (x := v) (y := 0) fun i => by
      rw [zero_mul, neg_add_eq_sub, sub_nonpos]
      exact mul_le_mul_of_nonneg_left (htime i) hv
  rw [grid_pressure_zero k hp htotal hJ] at h
  linarith only [h]

theorem grid_pressure_certificate (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (hJ : 0 < J) (hbound : GridBound a Q R n k J) (htime : ∀ i, a.duration i ≤ T)
    (hv : 0 ≤ v) (hH : v * T + log J < gridRenyi a k q) :
    Admissible a Q R n (gridCharge a k J) ∧ blockPressure a (gridCharge a k J) q v < 0 :=
  ⟨grid_admissible hp hJ hbound,
    lt_of_le_of_lt (grid_pressure_le k hp htotal hJ htime hv q) (sub_neg.mpr hH)⟩

end JointCap
