import TwoStrips.Heights

/-!
# Constructing the integral change of variables
-/

open Polynomial
open scoped Polynomial

namespace TwoStrips
noncomputable section

variable {a : ℕ} {p q : ℤ[X]} {s U V : ℤ} {z : ℝ}

def transformedPoly (a : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    C ((a : ℤ)^(p.natDegree-i) * p.coeff i) * (X+1)^i

theorem transformed_identity (a : ℕ) (p : ℤ[X]) :
    Transformed a p (transformedPoly a p) := by
  unfold Transformed transformedPoly
  rw [sum_comp]
  conv_rhs => arg 2; rw [p.as_sum_range_C_mul_X_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [mul_comp, C_comp, pow_comp, add_comp, X_comp, one_comp, sub_add_cancel, mul_pow]
  rw [map_mul, ← map_pow]
  have hpow : C ((a : ℤ)^p.natDegree) =
      C ((a : ℤ)^(p.natDegree-i)) * C ((a : ℤ)^i) := by
    rw [← map_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow]
  ring

theorem transformed_primitive (ha : 0 < a) (hp : p ≠ 0) :
    ∃ (s : ℤ) (q : ℤ[X]), s ≠ 0 ∧ q.IsPrimitive ∧ Transformed a p (C s * q) := by
  let d := transformedPoly a p
  have hd : d ≠ 0 := by
    intro he
    have hh : d.comp (C (a : ℤ) * X - 1) = C ((a : ℤ)^p.natDegree)*p :=
      transformed_identity a p
    rw [he, zero_comp] at hh
    exact mul_ne_zero (C_ne_zero.mpr (by positivity)) hp hh.symm
  refine ⟨d.content, d.primPart, mt content_eq_zero_iff.mp hd, d.isPrimitive_primPart, ?_⟩
  rw [← d.eq_C_content_mul_primPart]
  exact transformed_identity a p

theorem Transformed.eval_scaled (h : Transformed a p (C s * q))
    (hUV : (a : ℤ)*U = 1+V) : s*q.eval V = (a : ℤ)^p.natDegree * p.eval U := by
  have he := congrArg (Polynomial.eval U) h
  simp only [eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one, hUV,
    add_sub_cancel_left] at he
  exact he

theorem Transformed.integral (h : Transformed a p (C s * q))
    (hUV : (a : ℤ)*U = 1+V) (hz : IntegralReal (((p.eval U : ℤ) : ℝ) * z)) :
    IntegralReal ((s : ℝ) * ((q.eval V : ℤ) : ℝ) * z) := by
  obtain ⟨b,hb⟩ := hz
  refine ⟨(a : ℤ)^p.natDegree * b, ?_⟩
  rw [← Int.cast_mul, h.eval_scaled hUV, Int.cast_mul, mul_assoc, hb, Int.cast_mul]

end
end TwoStrips
