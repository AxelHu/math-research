import HolomorphicOverlaps.PlaneDisjoint

/-!
# A disk under reciprocal inversion

Completing a square gives the center and radius with the correct
orientation for a negative real residue. Boundary points are included.
-/

noncomputable section
namespace HolomorphicOverlaps
open Set Metric
open scoped ComplexConjugate

lemma circle_square (v x : ℂ) (τ r d : ℝ) (hd : d = ‖v‖^2 - r^2) :
    ‖(d : ℂ) * x + τ * conj v‖^2 - (τ * r)^2 =
      d * (‖v * x + τ‖^2 - (r * ‖x‖)^2) := by
  rw [mul_pow r, Complex.sq_norm x, Complex.sq_norm, Complex.sq_norm]
  rw [Complex.sq_norm] at hd
  subst d
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

lemma circle_test (v x : ℂ) {τ r d : ℝ} (ht : 0 < τ) (hr : 0 ≤ r)
    (hd : d = ‖v‖^2 - r^2) (hp : 0 < d) :
    ‖v * x + τ‖ ≤ r * ‖x‖ ↔ ‖(d : ℂ) * x + τ * conj v‖ ≤ τ * r := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ r * ‖x‖),
    ← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ τ * r),
    ← sub_nonpos, ← sub_nonpos (a := ‖(d : ℂ) * x + τ * conj v‖^2)]
  rw [circle_square v x τ r d hd]
  constructor
  · exact mul_nonpos_of_nonneg_of_nonpos hp.le
  intro h
  by_contra! h'
  exact (mul_pos hp h').not_ge h

lemma circle_recenter (v z b : ℂ) {τ r d : ℝ} (hp : 0 < d) :
    ‖(d : ℂ) * (z - b) + τ * conj v‖ ≤ τ * r ↔
      z ∈ closedBall (b - τ * conj v / d) (τ * r / d) := by
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  have he : z - (b - τ * conj v / d) = ((d : ℂ) * (z - b) + τ * conj v) / d := by
    field_simp
    ring
  rw [mem_closedBall, dist_eq_norm, he, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp, div_le_div_iff_of_pos_right hp]

end HolomorphicOverlaps
