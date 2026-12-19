import JointCap.GridSmallLocal

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-! Reverse charge inequality, with the positive-support convention at
order zero. No division by an empty piece or unused charge is needed. -/

variable {q h x p c : ℝ}

theorem charge_tangent_reverse (h₀ : 0 ≤ q) (hq : q < 1)
    (hp : 0 < p) (hc : 0 < c) (hh : 0 < h) (hx : 0 ≤ x) :
    p * exp ((q - 1) * log (p / c)) * positivePower q x ≤
      p * x * exp ((q - 1) * log h) +
        ((q - 1) * exp ((q - 1) * log h)) * (p * x - h * c) := by
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx, positivePower, if_pos rfl, mul_zero, mul_zero, zero_mul, zero_add, zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hq.le) (exp_pos _).le) (neg_nonpos.mpr (mul_pos hh hc).le)
  have a := grid_power_tangent (mul_pos hp hx) hc hh h₀
  rw [show p * x / c = p / c * x by ring, Real.log_mul (div_pos hp hc).ne' hx.ne',
    mul_add (q - 1) (log (p / c)), exp_add] at a
  rw [positivePower, if_neg hx.ne', ← grid_mass_power hx q]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hq)
  convert (neg_le_neg a) using 1 <;> ring

theorem charge_holder_reverse {I : Type*} {s : Finset I} {p c x : I → ℝ}
    (h₀ : 0 ≤ q) (hq : q < 1)
    (hp : ∀ i ∈ s, 0 < p i) (hc : ∀ i ∈ s, 0 < c i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hh : h = ∑ i ∈ s, p i * x i) (hs : ∑ i ∈ s, c i ≤ 1) :
    ∑ i ∈ s, p i * exp ((q - 1) * log (p i / c i)) * positivePower q (x i) ≤
      positivePower q h := by
  have hn : ∀ i ∈ s, 0 ≤ p i * x i := fun i hi => mul_nonneg (hp i hi).le (hx i hi)
  have h0 : 0 ≤ h := hh.symm ▸ Finset.sum_nonneg hn
  rcases h0.eq_or_lt with h0 | h0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (hh.symm.trans h0.symm)
    rw [← h0, positivePower, if_pos rfl]
    exact le_of_eq (Finset.sum_eq_zero fun i hi => by
      have hxi := (mul_eq_zero.mp (hz i hi)).resolve_left (hp i hi).ne'
      rw [hxi, positivePower, if_pos rfl, mul_zero])
  apply le_trans (Finset.sum_le_sum fun i hi =>
    charge_tangent_reverse h₀ hq (hp i hi) (hc i hi) h0 (hx i hi))
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← hh, grid_mass_power h0,
    positivePower, if_neg h0.ne']
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq.le) (exp_pos _).le)
    (sub_nonneg.mpr (mul_le_of_le_one_right h0.le hs)))

end JointCap
