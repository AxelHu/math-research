import SharpRemainder.Advance

/-! The internal mass recursion, including the diffuse part, and its
transport of the symmetric coefficients used by the sharp inequality. -/

noncomputable section
namespace SharpRemainder.Law.State

variable (x : State)

theorem r_le : x.r ≤ 1 := x.legal

theorem total_next :
    x.a*x.lam + total ((1-x.r)*x.ζ) (advance (1-x.r) x.xs) =
      x.r - (2*x.a*x.b+2*x.e) := by
  rw [total_advance]
  unfold r lam b e
  ring

def evolve : State where
  a := x.a*x.lam
  ζ := (1-x.r)*x.ζ
  xs := advance (1-x.r) x.xs
  ha := mul_pos x.ha x.lam_pos
  hz := mul_nonneg (sub_nonneg.mpr x.r_le) x.hz
  atoms := by
    have h : 1-x.r+x.a = x.lam := by unfold r lam; ring
    simpa only [h] using x.atoms.advance_atoms (sub_nonneg.mpr x.r_le)
  legal := by
    rw [x.total_next]
    linarith [x.r_le, mul_nonneg x.ha.le x.b_nn, x.e_nn]

theorem next_r : x.evolve.r = x.r - (2*x.a*x.b+2*x.e) := x.total_next
theorem next_a : x.evolve.a = x.a*x.lam := rfl

theorem pair_next : x.evolve.e = x.e - (2*x.a+x.b)*x.e - 3*x.f +
    (x.r*x.a*x.e + (3*x.a+x.b)*x.f + x.e^2 + 2*x.g) := by
  change pair ((1-x.r)*x.ζ) (advance (1-x.r) x.xs) = _
  rw [pair_advance]
  unfold r b e f g
  ring

theorem next_H : x.evolve.H = x.H * gen x.u x.ζ x.xs := by
  have hu : (1-x.r)*(-1/x.a*x.u) = -1/x.a + x.u := by
    unfold u
    field_simp [x.ha.ne',x.lam_pos.ne']
    unfold lam r
    ring
  have hv : -1/(x.a*x.lam) = -1/x.a*x.u := by unfold u; ring
  change gen (-1/(x.a*x.lam)) ((1-x.r)*x.ζ) (advance (1-x.r) x.xs) = _
  rw [hv, gen_advance hu]
  rfl

theorem next_P : x.evolve.data.P = x.data.P*(1+x.w) := by
  rw [Data.P, Data.P, data_a, data_a, data_H, data_H, next_H, next_a]
  unfold w
  ring

theorem next_b : x.evolve.b = x.b - x.a*x.b - 2*x.e := by
  have h := x.next_r
  unfold r at h
  rw [next_a] at h
  unfold lam at h
  linarith

theorem next_lam : x.lam ≤ x.evolve.lam := by
  unfold lam
  rw [next_b]
  linarith [mul_nonneg x.ha.le x.b_nn, x.e_nn]

end SharpRemainder.Law.State
