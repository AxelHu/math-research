import TwoStrips.Lifts

/-!
# Turning congruences into recurrences

The signed integer factor `s` is allowed to share prime factors with the
denominator. It is divided out only after the real identity is proved.
-/

open Real Polynomial
open scoped Polynomial

namespace TwoStrips
noncomputable section

variable {r k D : ℕ} {w z : ℝ} {x : ℕ → ℝ} {p : ℤ[X]} {s U : ℤ}

def Represents (U : ℤ) (z : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, IntegralReal (x i - (U : ℝ)^i * z)

def coeffMass (r : ℕ) (s : ℤ) (p : ℤ[X]) : ℝ :=
  ∑ u ∈ Finset.range (r+1), |(s : ℝ) * (p.coeff u : ℝ)|

theorem Represents.geometric (h : Represents U z x) (L : ℕ) :
    GeometricModOne L x U := by
  intro i _
  obtain ⟨b, hb⟩ := h i
  obtain ⟨c, hc⟩ := h 0
  refine ⟨b-U^i*c, ?_⟩
  push_cast
  rw [← hb, ← hc, pow_zero]
  ring

theorem Represents.denominator (h : Represents U z x) (hd : IntegralReal (D*z)) :
    IntegralReal (D*x 0) := by
  obtain ⟨b,hb⟩ := h 0
  obtain ⟨c,hc⟩ := hd
  refine ⟨(D : ℤ)*b+c, ?_⟩
  push_cast
  rw [← hb, ← hc, pow_zero]
  ring

theorem Represents.residue (h : Represents U z x) (hdeg : p.natDegree ≤ r) (n : ℕ) :
    IntegralReal ((∑ u ∈ Finset.range (r+1), x (n+u)*(p.coeff u : ℝ)) -
        (U : ℝ)^n * ((p.eval U : ℤ) : ℝ) * z) := by
  unfold Represents IntegralReal at h
  choose b hb using h
  refine ⟨∑ u ∈ Finset.range (r+1), b (n+u)*p.coeff u, ?_⟩
  rw [Polynomial.eval_eq_sum_range' (show p.natDegree < r+1 by omega)]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← hb, pow_add]
  ring

theorem Represents.recurrence (h : Represents U z x) (hw : 0 < w)
    (hdeg : p.natDegree ≤ r)
    (hb : ∀ i < r+r+k-1, |x i| ≤ exp (-6*w))
    (hs : s ≠ 0) (hmass : coeffMass r s p ≤ exp (2*w))
    (heval : IntegralReal ((s : ℝ) * ((p.eval U : ℤ) : ℝ) * z)) :
    Recurs r k x p.coeff := by
  intro n hn
  let y := ∑ u ∈ Finset.range (r+1), x (n+u)*(p.coeff u : ℝ)
  have hy : IntegralReal ((s : ℝ)*y) := by
    obtain ⟨b, hb'⟩ := h.residue hdeg n
    obtain ⟨c, hc⟩ := heval
    refine ⟨s*b+U^n*c, ?_⟩
    push_cast
    rw [← hb', ← hc]
    dsimp [y]
    ring
  have hys : |(s : ℝ)*y| < 1 := by
    calc
      _ ≤ exp (-6*w) * coeffMass r s p := by
        unfold y coeffMass
        rw [Finset.mul_sum, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro u hu
        rw [Finset.mem_range] at hu
        rw [mul_left_comm, abs_mul]
        exact mul_le_mul_of_nonneg_right (hb _ (by omega)) (abs_nonneg _)
      _ ≤ exp (-6*w) * exp (2*w) := mul_le_mul_of_nonneg_left hmass (by positivity)
      _ < 1 := by rw [← Real.exp_add, Real.exp_lt_one_iff]; linarith
  exact (mul_eq_zero.mp (hy.eq_zero hys)).resolve_left (by exact_mod_cast hs)

theorem Represents.axis (h : Represents U z x) (hw : 0 < w)
    (hdeg : p.natDegree ≤ r) (hd : IntegralReal (D*z))
    (hb : ∀ i < r+r+k-1, |x i| ≤ exp (-6*w))
    (hs : s ≠ 0) (hmass : coeffMass r s p ≤ exp (2*w))
    (heval : IntegralReal ((s : ℝ) * ((p.eval U : ℤ) : ℝ) * z))
    (hhead : (headBlock r x).det ≠ 0) : Axis r k D p := by
  refine ⟨x, U, h.geometric _, h.denominator hd, ?_,
    h.recurrence hw hdeg hb hs hmass heval, hhead⟩
  intro i hi
  exact (hb i hi).trans (Real.exp_le_one_iff.mpr (by linarith))

end
end TwoStrips
