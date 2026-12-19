import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! A supporting plane for the turning height. The remainder is a sum
of nonnegative scalar relative entropy terms and a single square. -/

noncomputable section
namespace TableFrequencies

open Finset Real
variable {ι : Type*} [Fintype ι]

def divergence (x y : ℝ) := x * log (x/y) - x + y

theorem divergence_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ divergence x y := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne', mul_sub x (y/x), mul_div_cancel₀ _ hx.ne'] at h
  rw [divergence, Real.log_div hx.ne' hy.ne']
  linarith only [h]

def mass (a : ι → ℝ) := ∑ i, a i

def equation (a : ι → ℝ) (r t : ℝ) :=
  (∑ i, a i * log (a i/t)) + mass a + mass a ^ 2 / (r*t)

def scale (a : ι → ℝ) (r t : ℝ) :=
  mass a/t + mass a ^ 2 / (r*t^2)

def plane (a c : ι → ℝ) (r t : ℝ) :=
  ∑ i, c i * (log (a i/t) + 2 + 2*mass a/(r*t))

def residual (a c : ι → ℝ) (r t u : ℝ) :=
  (∑ i, divergence (c i) (a i*u/t)) +
    (mass c - mass a*u/t)^2/(r*u)

theorem plane_self (a : ι → ℝ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (h : equation a r t = 0) : plane a a r t = scale a r t * t := by
  unfold equation at h
  simp only [plane, mul_add, sum_add_distrib, ← sum_mul, scale, mass] at *
  field_simp at h ⊢
  linarith only [h]

theorem plane_identity {a c : ι → ℝ} {r t u : ℝ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) :
    equation c r u + scale a r t * u - plane a c r t = residual a c r t u := by
  have hs : (∑ i, divergence (c i) (a i*u/t)) =
      (∑ i, c i * log (c i/u)) - (∑ i, c i * log (a i/t)) -
      mass c + mass a*u/t := by
    rw [div_eq_mul_inv (mass a*u)]
    simp only [mass, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [divergence, Real.log_div (hc i).ne' (div_pos (mul_pos (ha i) hu) ht).ne',
      Real.log_div (mul_pos (ha i) hu).ne' ht.ne', Real.log_mul (ha i).ne' hu.ne',
      Real.log_div (hc i).ne' hu.ne', Real.log_div (ha i).ne' ht.ne']
    ring
  rw [residual, hs]
  simp only [equation, scale, plane, mul_add, sum_add_distrib, ← sum_mul, mass]
  field_simp
  ring

theorem plane_lower {a c : ι → ℝ} {r t u : ℝ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (he : equation c r u = 0) :
    plane a c r t ≤ scale a r t * u := by
  have h := plane_identity ha hc hr ht hu
  rw [he, zero_add] at h
  rw [← sub_nonneg, h, residual]
  exact add_nonneg (sum_nonneg fun i _ =>
    divergence_nonneg (hc i) (div_pos (mul_pos (ha i) hu) ht))
    (div_nonneg (sq_nonneg _) (mul_pos hr hu).le)

def curvature (a x : ι → ℝ) (r t L : ℝ) :=
  ((∑ i, (x i - a i*L/t)^2 / (2*a i)) +
    (mass x - mass a*L/t)^2/(r*t)) / scale a r t

theorem curvature_nonneg {a : ι → ℝ} (x : ι → ℝ) {r t : ℝ} (L : ℝ)
    (ha : ∀ i, 0 < a i) (hr : 0 < r) (ht : 0 < t) :
    0 ≤ curvature a x r t L := by
  have hA : 0 ≤ mass a := sum_nonneg fun i _ => (ha i).le
  unfold curvature scale
  refine div_nonneg (add_nonneg (sum_nonneg ?_) ?_) ?_
  · intro i _
    exact div_nonneg (sq_nonneg _) (mul_pos (by norm_num) (ha i)).le
  · positivity
  · positivity

end TableFrequencies
