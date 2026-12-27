import IsolatedClusters.CubicScale
import IsolatedClusters.Windows

/-!
# Reading the planar analytic signal

A single coordinate is used twice, first on the entire attractor to
identify the strip, then on the strip to read the normalised residual.
The tighter width applies to every low point, not just the chosen centre.
-/

noncomputable section

namespace IsolatedClusters.Plane

open SparseMarkers

theorem coordinate (x y : E) : |x.1 - y.1| ≤ eu x y :=
  (components x y).1.trans (eu_compare x y).1

private theorem plane_bound {x y : E} {D : ℝ} (hp : 0 < D)
    (hx : |x.1 - y.1| ≤ 2 * D) (hy : |x.2 - y.2| ≤ D) : eu x y < 4 * D := by
  apply (Real.sqrt_lt (by positivity) (by positivity : (0:ℝ) ≤ 4 * D)).mpr
  have h₁ := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have h₂ := sq_le_sq.mpr (hy.trans (le_abs_self _))
  linarith [sq_pos_of_pos hp]

theorem window {n j : ℕ} {x : E} (hx : x ∈ K) (hn : Near j x)
    (ht : 2 * r ^ (6 * n + 1) ≤ width j * R n j) :
    Window K eu Prod.fst (strip n) (Near j) (strip n x) (R n j)
      (4 * (width j * R n j)) := by
  refine ⟨K_strip n hx, ?_, ?_, ?_⟩
  · intro z hz he
    have h := abs_le.mp ((coordinate _ _).trans he)
    exact read_strip n hz (by linarith [Ru n j, strip_x n hx])
      (by linarith [Ru n j, strip_x n hx])
  · intro y hy he
    rw [horizontal n j] at he
    exact sign_test hn hy (le_of_mul_le_mul_left (by simpa using he) (Rp n j))
  · intro y hy hm
    have hu : |q j x - q j y| ≤ 2 * width j := by
      linarith [abs_sub (q j x) (q j y), cubic_width j hx hn, cubic_width j hy hm]
    apply plane_bound (mul_pos (width_pos j) (Rp n j))
    · rw [horizontal n j]
      linarith [mul_le_mul_of_nonneg_left hu (Rp n j).le]
    · rw [abs_le]
      constructor <;> linarith [strip_y n hx, strip_y n hy]

theorem explicit_window (j : ℕ) :
    ∃ x ∈ K, Near j x ∧ radius j < eu (strip (2 * k j) x) 0 ∧
      Window K eu Prod.fst (strip (2 * k j)) (Near j) (strip (2 * k j) x)
        (radius j) (resolution j) := by
  obtain ⟨x, hx, hn⟩ := (isolated j).1
  have hw := window hx hn (vertical_budget j)
  have h := outside (2 * k j) j hx
  rw [radius_eq] at hw h
  rw [← mul_assoc, ratio_eq] at hw
  exact ⟨x, hx, hn, h, hw⟩

/-- Each radius is witnessed by a centre in K and the point 0 in K outside.
The log scale is an identity for these chosen radii, not an optimality claim. -/
theorem explicit_annuli (j : ℕ) :
    0 < resolution j ∧ resolution j < radius j ∧
    Real.log (radius j / resolution j) =
      Real.log 4 * ((5 * (Real.log (1 / radius j) / Real.log 1024) + 13) / 448) ^ exponent ∧
    (0 : E) ∈ K ∧ ∃ z ∈ K, radius j < eu z 0 ∧
      ∀ y ∈ K, eu z y ≤ radius j → eu z y < resolution j := by
  obtain ⟨x, _, _, h, hw⟩ := explicit_window j
  exact ⟨mul_pos (fraction_pos j) (radius_pos j),
    mul_lt_of_lt_one_left (radius_pos j) (fraction_lt j), log_scale j, K_start,
    _, hw.centre, h, hw.annulus coordinate⟩

theorem windows : Windows K eu Prod.fst := by
  intro L ε hL hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
    (lt_min hε (show (0 : ℝ) < 1 / L by positivity))
    (show (1 : ℝ) / 4 < 1 by norm_num)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hj
  obtain ⟨_, _, _, _, hw⟩ := explicit_window j
  have he := (lt_div_iff₀ hL).mp ((fraction_small j).trans_lt h₂)
  refine ⟨_, _, _, radius j, resolution j, mul_pos (fraction_pos j) (radius_pos j),
    mul_lt_of_lt_one_left (radius_pos j) (fraction_lt j), (radius_small j).trans_lt h₁, ?_, hw⟩
  rw [resolution, ← mul_assoc, mul_comm L]
  exact mul_lt_of_lt_one_left (radius_pos j) he

theorem conclusions : (¬ Uniform K eu) ∧ lowerExponents K eu = {0} :=
  ⟨windows.fail_uniform coordinate, windows.lower_zero coordinate (by intro z; simp [eu])⟩

end IsolatedClusters.Plane
