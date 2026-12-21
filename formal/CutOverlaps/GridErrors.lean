import CutOverlaps.SecantPrice

/-! The single precision inequality on the observed grid
supplies two errors. One pays the fine mesh and the other pays
the bottom of the test window. -/

noncomputable section
namespace CutOverlaps.TestGeometry
open Components Angles Phase Grid

variable {v L j M k : ℕ} {V F t w C ε : ℝ}

theorem mesh_mono (le : v ≤ j) : period j ≤ period v :=
  tolerance_anti (by exact_mod_cast le)

theorem expand_period (le : v ≤ j) : (2:ℝ)^v * period j = period (j-v) := by
  conv_lhs => rw [←Nat.add_sub_of_le le,period_add,←mul_assoc,cancel_period,one_mul]

theorem scaled_gap (le : v ≤ j) (width : w ≤ t*L)
    (lo : tolerance ((j:ℝ)+w) ≤ V*F) (hi : V*F ≤ period j) :
    period (j-v) * tolerance (t*L) ≤ (2:ℝ)^v * V * F ∧
      (2:ℝ)^v * V * F ≤ period (j-v) := by
  rw [←expand_period le,mul_assoc ((2:ℝ)^v) V,mul_assoc]
  have a : 0 ≤ (2:ℝ)^v := by positivity
  rw [tolerance_add] at lo
  exact ⟨mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (tolerance_anti width) (period_pos j).le).trans lo) a,
    mul_le_mul_of_nonneg_left hi a⟩

theorem scale_error (le : v ≤ j) (pos : 0 ≤ V) (up : V ≤ 2^k)
    (fine : 2*j+k ≤ M) (small : ε ≤ 2*period M) :
    (2:ℝ)^v*V*ε ≤ 2*period (j-v)*period j := by
  have nz : 0 ≤ (2:ℝ)^v := by positivity
  have q := small.trans (mul_le_mul_of_nonneg_left (mesh_mono fine) zero_le_two)
  rw [two_mul j,period_add,period_add] at q
  refine (mul_le_mul_of_nonneg_left q (mul_nonneg nz pos)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left up nz)
    (by have := period_pos j; have := period_pos k; positivity)).trans_eq ?_
  rw [←expand_period le]
  calc
    _ = 2*((2:ℝ)^v * period j)*period j*((2:ℝ)^k*period k) := by ring
    _ = _ := by rw [cancel_period,mul_one]

theorem pay_error (big : 1 ≤ C) (thin : t ≤ 1)
    (early : 2*L ≤ j) (small : 4*C*period L ≤ 1)
    (err : ε ≤ 2*period (j-v)*period j) :
    ε ≤ period (j-v)*period L ∧ 2*C*ε ≤ period (j-v)*tolerance (t*L) := by
  have pp := (period_pos L).le
  have nn := zero_le_one.trans big
  have pay : 4*C*period j ≤ period L := by
    refine (mul_le_mul_of_nonneg_left (mesh_mono early) (by positivity : 0 ≤ 4*C)).trans ?_
    rw [two_mul L,period_add,←mul_assoc]
    exact mul_le_of_le_one_left pp small
  have hand : 2 * C * ε ≤ period (j-v)*period L := by
    refine (mul_le_mul_of_nonneg_left err (by positivity : 0 ≤ 2*C)).trans ?_
    exact le_trans (by ring_nf; exact le_rfl :
      2*C*(2*period (j-v)*period j) ≤ period (j-v)*(4*C*period j))
      (mul_le_mul_of_nonneg_left pay (period_pos _).le)
  constructor
  · have a := (mul_le_mul_of_nonneg_right (show 2 ≤ 4*C by linarith only [big])
      (period_pos j).le).trans pay
    rw [mul_comm 2,mul_assoc] at err
    exact err.trans (mul_le_mul_of_nonneg_left a (period_pos _).le)
  exact hand.trans (mul_le_mul_of_nonneg_left (tolerance_anti
    (mul_le_of_le_one_left (Nat.cast_nonneg _) thin)) (period_pos _).le)

end CutOverlaps.TestGeometry
