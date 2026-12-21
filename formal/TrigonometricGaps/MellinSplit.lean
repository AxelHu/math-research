import TrigonometricGaps.MellinMeasure
import Mathlib.LinearAlgebra.Lagrange

/-!
Write the Mellin exponent as k+v. The barycentric formula applied to
X^k reduces the integral over any open unit strip to simple poles with
exponent 0 < v < 1.
-/

noncomputable section
open Set Real MeasureTheory

namespace TrigonometricGaps.Mellin

variable {B : Finset ℝ} {s : ℝ} {k : ℕ}

theorem Symmetric.inj (hB : Symmetric B) : Set.InjOn root B := by
  intro s hs t ht he
  exact root_inj ⟨(hB.bounds s hs).1.le, (hB.bounds s hs).2⟩
    ⟨(hB.bounds t ht).1.le, (hB.bounds t ht).2⟩ he

theorem root_add (s t : ℝ) : root (s+t) = root s * root t := by
  simp [root, add_mul, Complex.exp_add]

theorem root_nat (k : ℕ) (s : ℝ) : root (k*s) = root s ^ k := by
  simp [root, mul_assoc, Complex.exp_nat_mul]

theorem root_shift (s : ℝ) : root (s - 2*π) = root s := by
  unfold root
  push_cast
  rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

theorem root_minus_pi (s : ℝ) : root (s - π) = -root s := by
  unfold root
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

/-- P(1)/P'(ζ). -/
def coeff (B : Finset ℝ) (s : ℝ) : ℂ :=
  den B 0 * Lagrange.nodalWeight B root s

private theorem barycentric (hB : Symmetric B) (hk : k < B.card) (u : ℝ) :
    (exp u : ℂ)^k =
      den B u * ∑ s ∈ B, Lagrange.nodalWeight B root s *
        ((exp u : ℂ) - root s)⁻¹ * root s ^ k := by
  have hdeg : ((Polynomial.X : Polynomial ℂ)^k).degree < B.card := by
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hk
  have he := Lagrange.eval_interpolate_not_at_node (fun s => Polynomial.eval (root s)
    ((Polynomial.X : Polynomial ℂ)^k)) (s := B) (v := root)
    (fun _ hs => hB.root_ne hs u)
  rw [← Lagrange.eq_interpolate hB.inj hdeg, Lagrange.eval_nodal] at he
  simpa only [Polynomial.eval_pow, Polynomial.eval_X, den] using he

def single (s v u : ℝ) : ℂ :=
  (exp (v*u) : ℂ) / ((exp u : ℂ) + root (s-π))

theorem Symmetric.split (hB : Symmetric B) (hk : k < B.card) (v u : ℝ) :
    ((ratio B u * exp (((k : ℝ)+v)*u) : ℝ) : ℂ) =
      ∑ s ∈ B, coeff B s * root s ^ k * single s v u := by
  rw [add_mul, Real.exp_add, Real.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_pow, hB.ratio_eq, barycentric hB hk, ← mul_assoc,
    ← mul_assoc, div_mul_cancel₀ _ (hB.den_ne u), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [single, coeff, root_minus_pi, ← sub_eq_add_neg, div_eq_mul_inv]
  ring

end TrigonometricGaps.Mellin
