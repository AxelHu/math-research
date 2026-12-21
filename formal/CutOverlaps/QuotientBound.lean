import CutOverlaps.WindowError

/-! Clearing the outer derivative in the Taylor residual and
comparing the targets obtained at two inputs of a common label. -/

noncomputable section
namespace CutOverlaps.Amplitude

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {x d f e g a : 𝕜}
    {C V q h u : ℝ}

theorem denominator (lo : 1 ≤ C*(V*‖d‖)) : d ≠ 0 := by
  intro eq
  simp only [eq,norm_zero,mul_zero] at lo
  exact one_ne_zero (le_antisymm lo zero_le_one)

theorem clear (pos : 0 ≤ C) (lo : 1 ≤ C*(V*‖d‖)) (bound : V*‖x*d‖ ≤ q) :
    ‖x‖ ≤ C*q := by
  rw [norm_mul] at bound
  exact le_trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right lo (norm_nonneg x))
    (le_trans (by ring_nf; exact le_rfl : C*(V*‖d‖)*‖x‖ ≤ C*(V*(‖x‖*‖d‖)))
      (mul_le_mul_of_nonneg_left bound pos))

theorem clear_residual (pos : 0 ≤ C) (lo : 1 ≤ C*(V*‖d‖))
    (bound : ‖a‖*V*‖x*(d*g)-f‖ ≤ q) :
    ‖x*(a*g)-a*(f/d)‖ ≤ C*q := by
  apply clear pos lo
  have eq : (x*(a*g)-a*(f/d))*d = a*(x*(d*g)-f) := by
    have nz := denominator lo
    field_simp
  rw [eq,norm_mul,←mul_assoc,mul_comm V]
  exact bound

theorem target_diff (c : 0 ≤ C) (v : 0 ≤ V) (nn : 0 ≤ h) (lo : 1 ≤ C*(V*‖d‖))
    (lo' : 1 ≤ C*(V*‖e‖)) (base : ‖a‖ * V * ‖g‖ ≤ C*u)
    (delta : ‖a‖ * V * ‖f-g‖ ≤ C*u*h) (var : ‖d-e‖ ≤ C*h*‖e‖) :
    ‖a*(f/d)-a*(g/e)‖ ≤ C*(C+C^2)*u*h := by
  rw [mul_assoc C (C+C^2),mul_assoc C]
  apply clear c lo
  have err : ‖g/e‖ * ‖d-e‖ ≤ ‖g‖*(C*h) := by
    refine (mul_le_mul_of_nonneg_left var (norm_nonneg _)).trans_eq ?_
    rw [norm_div]
    have nz := (norm_ne_zero_iff.mpr (denominator lo'))
    field_simp
  have eq : (a*(f/d)-a*(g/e))*d = a*((f-g) - (g/e)*(d-e)) := by
    have nz := denominator lo
    have nz' := denominator lo'
    field_simp
    ring
  rw [eq,norm_mul,←mul_assoc,mul_comm V]
  have b := norm_sub_le (f-g) (g/e*(d-e))
  rw [norm_mul] at b
  have first := mul_le_mul_of_nonneg_left (b.trans (add_le_add le_rfl err))
    (mul_nonneg (norm_nonneg a) v)
  rw [mul_add] at first
  apply first.trans
  rw [←mul_assoc (‖a‖*V) ‖g‖]
  exact (add_le_add delta (mul_le_mul_of_nonneg_right base (mul_nonneg c nn))).trans_eq
    (by ring)

end CutOverlaps.Amplitude
