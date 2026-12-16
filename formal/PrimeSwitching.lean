import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Numerical descent for prime switching and the two low-degree conic lifts.
No conjecture, height inequality, or geometric statement is used as an axiom.
-/

namespace PrimeSwitching

/-- The vertical-degree inequality is v ≥ a, where a measures the
exponent in a fibre. The determinant contributes the triangular number. -/
theorem parameter_bound {u a v w : ℝ} (r : ℕ) (vertical : a ≤ v)
    (normal : w ≤ r*(u-v) - r*(r-1:ℝ)*a/2) :
    w ≤ r*u - r*(r+1:ℝ)*a/2 := by
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  linarith [mul_nonneg hr (sub_nonneg.mpr vertical)]

/-- A positive gap forces another on a surface with a smaller budget.
The curve clause is the bound on one-dimensional parameter spaces. -/
theorem rank_reduction (B : ℝ → ℝ → Prop)
    {u s a w : ℝ} {r : ℕ} (gap : u < s) (hu : 0 ≤ u)
    (big : s/2 < a) (pos : 0 < r) (hw : 0 ≤ w)
    (bound : w ≤ r*u - r*(r+1:ℝ)*a/2)
    (curve : r = 1 → s-a ≤ w) (surface : r = 2 → B (s-a) w) :
    r = 2 ∧ B (s-a) w ∧ 2*w < u ∧ s-u < (s-a)-w ∧ 3*(s-u) < u := by
  have ha : 0 < a := by linarith
  have hru : 0 < (r:ℝ) := by exact_mod_cast pos
  have small : r ≤ 2 := by
    by_contra! h
    have h3 : (3:ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by omega)
    have hmul : 2*u < (r+1:ℝ) * a := by nlinarith
    linarith only [bound,hw,mul_lt_mul_of_pos_left hmul hru]
  have he : r = 2 := by
    by_contra h
    have h1 : r = 1 := by omega
    rw [h1, Nat.cast_one] at bound
    linarith only [gap, bound, curve h1]
  rw [he, Nat.cast_ofNat] at bound
  exact ⟨he, surface he, by linarith, by linarith, by linarith⟩

/-- The singleton occurrence inequalities already rule out any
positive gap. Neither uniform constants nor uniformity under iteration
are part of the hypotheses. -/
theorem no_gap (B : ℝ → ℝ → Prop)
    (switch : ∀ s u, B s u → u < s → 0 ≤ u ∧
      ∃ (a v w : ℝ) (r : ℕ), s/2 < a ∧ 0 < r ∧ 0 ≤ w ∧ a ≤ v ∧
        w ≤ r*(u-v) - r*(r-1:ℝ)*a/2 ∧ (r = 1 → s-a ≤ w) ∧
        (r = 2 → B (s-a) w)) :
    ∀ s u, B s u → s ≤ u := by
  have iter (k : ℕ) : ∀ s u : ℝ, B s u → u < s → (k:ℝ)*(s-u) < u := by
    induction k with
    | zero =>
      intro s u hb h
      obtain ⟨hu,a,v,w,r,h1,h2,h3,h4,h5,h6,h7⟩ := switch s u hb h
      obtain ⟨_,_,_,_,hx⟩ := rank_reduction B h hu h1 h2 h3 (parameter_bound r h4 h5) h6 h7
      rw [Nat.cast_zero]
      linarith
    | succ k ih =>
      intro s u hb h
      obtain ⟨hu,a,v,w,r,h1,h2,h3,h4,h5,h6,h7⟩ := switch s u hb h
      obtain ⟨_,hb',hw,hd,hs⟩ := rank_reduction B h hu h1 h2 h3
        (parameter_bound r h4 h5) h6 h7
      have aux := ih (s-a) w hb' (by linarith)
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  intro s u hb
  by_contra! h
  obtain ⟨k,hk⟩ := exists_nat_gt (u / (s-u))
  linarith only [iter k s u hb h, (div_lt_iff₀ (sub_pos.mpr h)).mp hk]

/-- A necessary Wronskian inequality for a conic already fails for d ≥ 6. -/
theorem conic_degree (d : ℕ) (h : 8*(d-2) ≤ 6*d-6) : d ≤ 5 := by omega

theorem quartic_section (x y z : ℝ) :
    (x+y+z)^4 + x^4 - y^4 - z^4 =
    2*(x+y)*(x+z)*(x^2+x*y+x*z+2*y^2+3*y*z+2*z^2) := by ring

theorem quintic_section (x y z : ℝ) :
    (-(x+y+z))^5 + x^5 + y^5 + z^5 =
    -5*(x+y)*(x+z)*(y+z)*(x^2+x*y+x*z+y^2+y*z+z^2) := by ring

theorem quartic_anisotropic (x y z : ℝ)
    (h : x^2+x*y+x*z+2*y^2+3*y*z+2*z^2 = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have eq : (2*x+y+z)^2 + 6*(y+z)^2 + (y-z)^2 = 0 := by linarith
  have a : (2*x+y+z)^2 = 0 := by nlinarith [sq_nonneg (y+z),sq_nonneg (y-z)]
  have b : (y+z)^2 = 0 := by nlinarith [sq_nonneg (y-z)]
  have c : (y-z)^2 = 0 := by linarith
  have := sq_eq_zero_iff.mp a
  have := sq_eq_zero_iff.mp b
  have := sq_eq_zero_iff.mp c
  exact ⟨by linarith, by linarith, by linarith⟩

theorem quintic_anisotropic (x y z : ℝ)
    (h : x^2+x*y+x*z+y^2+y*z+z^2 = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have a : x^2 + y^2 + z^2 + (x+y+z)^2 = 0 := by linarith
  have hx : x^2 = 0 := by nlinarith [sq_nonneg (x+y+z)]
  have hy : y^2 = 0 := by nlinarith [sq_nonneg (x+y+z)]
  have hz : z^2 = 0 := by nlinarith [sq_nonneg (x+y+z)]
  exact ⟨sq_eq_zero_iff.mp hx,sq_eq_zero_iff.mp hy,sq_eq_zero_iff.mp hz⟩

end PrimeSwitching
