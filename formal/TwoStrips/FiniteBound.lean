import TwoStrips.ShiftMeasure

/-!
# The finite quantitative estimate

Here r is the recurrence degree, k is the number of its shifted rows,
N = r + k and L = 2r + k - 1. The hypotheses involve only polynomial
and sequence data. In particular, no Gram or Mahler estimates are assumed.
-/

open Polynomial Matrix
open scoped Polynomial Matrix

namespace TwoStrips

noncomputable section
variable {r k D : ℕ} {m : ℤ} {p : ℤ[X]} {x : ℕ → ℝ}

/-- The matrix of the pairing on the power basis. -/
def headBlock (r : ℕ) (x : ℕ → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => x (i.val+j.val)

theorem complexPoly_ne_zero (hp : p.IsPrimitive) : complexPoly p ≠ 0 := by
  intro h
  have hall : ∀ i, p.coeff i = 0 := by
    intro i
    have hi := congrArg (fun q : ℂ[X] => q.coeff i) h
    simp [complexPoly] at hi
    exact hi
  exact hp.ne_zero (Polynomial.ext (by simp [hall]))

/-- Multiplicative form of the finite denominator bound. -/
theorem finite_power_bound
    (hr : 0 < r) (hD : 0 < D)
    (hx : GeometricModOne (r+r+k-1) x m)
    (hd : ∃ n : ℤ, (D : ℝ) * x 0 = n)
    (hb : ∀ i < r+r+k-1, |x i| ≤ 1)
    (hp : p.IsPrimitive) (hdeg : p.natDegree ≤ r)
    (hrec : Recurs r k x p.coeff)
    (hhead : (headBlock r x).det ≠ 0) :
    ((complexPoly p).mahlerMeasure^2)^k ≤
      (D : ℝ)^2 * ((r+k : ℕ) : ℝ)^r := by
  have hpos : 0 < (hankel r k x * (hankel r k x)ᵀ).det := by
    apply gram_positive_of_minor _ (Sum.inl : Fin r → Fin r ⊕ Fin k)
    have heq : (hankel r k x).submatrix id Sum.inl = headBlock r x := by
      ext i j
      simp [hankel, headBlock]
    rwa [heq]
  have hu : (hankel r k x * (hankel r k x)ᵀ).det ≤ ((r+k : ℕ) : ℝ)^r := by
    have hentry : ∀ i j, |hankel r k x i j| ≤ 1 := by
      intro i j
      exact hb (i.val + (finSumFinEquiv j).val)
        (by have := (finSumFinEquiv j).isLt; omega)
    simpa using gram_hadamard _ hentry
  exact (shifts_volume hdeg).trans <|
    (recurrence_volume hr hD hx hd (primitive_coeffs hp hdeg) hrec hpos).trans <|
      mul_le_mul_of_nonneg_left hu (sq_nonneg _)

/-- Logarithmic form of the complementary-minor estimate in the paper. -/
theorem finite_log_bound
    (hr : 0 < r) (hD : 0 < D)
    (hx : GeometricModOne (r+r+k-1) x m)
    (hd : ∃ n : ℤ, (D : ℝ) * x 0 = n)
    (hb : ∀ i < r+r+k-1, |x i| ≤ 1)
    (hp : p.IsPrimitive) (hdeg : p.natDegree ≤ r)
    (hrec : Recurs r k x p.coeff)
    (hhead : (headBlock r x).det ≠ 0) :
    (k : ℝ) * Real.log (complexPoly p).mahlerMeasure ≤
      Real.log D + (r : ℝ) / 2 * Real.log (r+k : ℕ) := by
  have hpos := mahlerMeasure_pos_of_ne_zero (complexPoly_ne_zero hp)
  have hpow := finite_power_bound hr hD hx hd hb hp hdeg hrec hhead
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog ⊢
  linarith

/-- A nonsingular window with a prescribed logarithmic measure forces a
lower bound on its denominator. This form is convenient for contradiction. -/
theorem denominator_obstruction
    (hr : 0 < r) (hD : 0 < D)
    (hx : GeometricModOne (r+r+k-1) x m)
    (hd : ∃ n : ℤ, (D : ℝ) * x 0 = n)
    (hb : ∀ i < r+r+k-1, |x i| ≤ 1)
    (hp : p.IsPrimitive) (hdeg : p.natDegree ≤ r)
    (hrec : Recurs r k x p.coeff)
    (hhead : (headBlock r x).det ≠ 0)
    {t w c : ℝ} (hc : 0 < c) (hw : 0 < w)
    (hlarge : c*w ≤ Real.log (complexPoly p).mahlerMeasure)
    (hlength : (4*t + r * Real.log (r+k : ℕ)) / (2*c*w) < (k : ℝ)) :
    2*t < Real.log D := by
  have hmain := finite_log_bound hr hD hx hd hb hp hdeg hrec hhead
  have hbnd := mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg (α := ℝ) k)
  have hsize := (div_lt_iff₀ (by positivity : 0 < 2*c*w)).mp hlength
  nlinarith

end
end TwoStrips
