import JointCap.GridReverse

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-! A sharp Holder inequality allowing both unused charge and zero child masses.
It transfers an assigned part of the tube, not the mass of the whole tube. -/

variable {q h x p c : ℝ}

theorem charge_tangent (hq : 1 < q) (hp : 0 < p) (hc : 0 < c) (hh : 0 < h)
    (hx : 0 ≤ x) :
    p * x * exp ((q - 1) * log h) +
        ((q - 1) * exp ((q - 1) * log h)) * (p * x - h * c)
      ≤ p * exp ((q - 1) * log (p / c)) * x ^ q := by
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx, Real.zero_rpow (zero_lt_one.trans hq).ne', mul_zero, zero_mul,
      zero_add, zero_sub, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hq.le)
      (exp_pos _).le) (neg_nonpos.mpr (mul_pos hh hc).le)
  have a := grid_power_tangent (mul_pos hp hx) hc hh (zero_lt_one.trans hq).le
  rw [show p * x / c = p / c * x by ring, Real.log_mul (div_pos hp hc).ne' hx.ne',
    mul_add (q - 1) (log (p / c)), exp_add] at a
  rw [← grid_mass_power hx q]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hq)
  convert a using 1 <;> ring

/-- Convexity on the active children, with slack in their total charge. -/
theorem charge_holder {I : Type*} {s : Finset I} {p c x : I → ℝ} (hq : 1 < q)
    (hp : ∀ i ∈ s, 0 < p i) (hc : ∀ i ∈ s, 0 < c i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hh : h = ∑ i ∈ s, p i * x i) (hs : ∑ i ∈ s, c i ≤ 1) :
    h ^ q ≤ ∑ i ∈ s, p i * exp ((q - 1) * log (p i / c i)) * x i ^ q := by
  have h0 : 0 ≤ h := hh.symm ▸
    Finset.sum_nonneg (fun i hi => mul_nonneg (hp i hi).le (hx i hi))
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (zero_lt_one.trans hq).ne']
    exact Finset.sum_nonneg fun i hi => mul_nonneg
      (mul_pos (hp i hi) (exp_pos _)).le (Real.rpow_nonneg (hx i hi) q)
  apply le_trans _ (Finset.sum_le_sum fun i hi =>
    charge_tangent hq (hp i hi) (hc i hi) h0 (hx i hi))
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← hh, grid_mass_power h0]
  exact le_add_of_nonneg_right (mul_nonneg (mul_pos (sub_pos.mpr hq) (exp_pos _)).le
    (sub_nonneg.mpr (mul_le_of_le_one_right h0.le hs)))

def normalizedMoment (q v t h : ℝ) : ℝ := h ^ q * exp ((q - 1) * (v * t))

def childFactor (a : Family V) (c : a.I → ℝ) (q v : ℝ) (i : a.I) : ℝ :=
  a.p i * exp ((q - 1) * (v * a.duration i + log (a.p i / c i)))

theorem sum_childFactor (a : Family V) (c : a.I → ℝ) (q v : ℝ) :
    ∑ i, childFactor a c q v i = blockMoment a c q v := rfl

theorem childFactor_mul (a : Family V) (c : a.I → ℝ) (q v t : ℝ) (i : a.I) (x : ℝ) :
    childFactor a c q v i * normalizedMoment q v (t - a.duration i) x =
      a.p i * exp ((q - 1) * log (a.p i / c i)) * x ^ q * exp ((q - 1) * (v * t)) := by
  unfold childFactor normalizedMoment
  rw [mul_mul_mul_comm (a.p i), ← exp_add, show
    (q - 1) * (v * a.duration i + log (a.p i / c i)) + (q - 1) * (v * (t - a.duration i))
      = (q - 1) * log (a.p i / c i) + (q - 1) * (v * t) by ring, exp_add]
  ring

end JointCap
