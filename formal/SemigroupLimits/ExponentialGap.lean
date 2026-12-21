import SemigroupLimits.Modes

/-!
# Exponential factors and strict one-sided spectral gaps

An exponential of a nonnegative-spectrum polynomial need not be a
polynomial. The average passes through the series in the Banach algebra
of continuous functions. This yields orthogonality against every finite
test on the other side of the cutoff, including the endpoints.
-/

namespace SemigroupLimits

noncomputable section
open Set

theorem exp_apply (Q : Wave) (x : Point) :
    (NormedSpace.exp Q) x = Complex.exp (Q x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x) (continuous_eval_const x) Q

theorem Modes.avg_mul_exp {P Q : Wave} (hP : Modes (Ioi 0) P)
    (hQ : Modes (Ici 0) Q) : avg (P * NormedSpace.exp Q) = 0 := by
  have hs := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) Q
  rw [NormedSpace.expSeries_apply_eq' (𝕂 := ℂ) Q] at hs
  have hm := (hs.mul_left P).map avgCLM avgCLM.continuous
  have hz : avgCLM ∘ (fun n : ℕ => P * ((n.factorial : ℂ)⁻¹ • Q^n)) =
      (fun _ => (0 : ℂ)) := by
    funext n
    have ht : Modes (Ioi 0) (P * ((n.factorial : ℂ)⁻¹ • Q^n)) :=
      hP.mul ((hQ.nonnegative_pow n).smul _) fun _ hi _ hj =>
        mem_Ioi.mpr (add_pos_of_pos_of_nonneg (mem_Ioi.mp hi) (mem_Ici.mp hj))
    exact ht.avg_eq_zero (by simp)
  rw [hz] at hm
  exact hm.unique hasSum_zero

/-- The pairing is linear in the test polynomial. -/
def Above (B : ℤ) (F : Wave) : Prop :=
  ∀ P : Wave, Modes (Iic B) P → avg (P * star F) = 0

theorem Modes.above_mul_exp {B : ℤ} {W Q : Wave}
    (hW : Modes (Ioi B) W) (hQ : Modes (Ici 0) Q) : Above B (W * NormedSpace.exp Q) := by
  intro P hP
  have hp : Modes (Ici (-B)) (star P) :=
    hP.conjugate fun _ hi => mem_Ici.mpr (neg_le_neg (mem_Iic.mp hi))
  have hu : Modes (Ioi 0) (star P * W) := hp.mul hW (by
    intro i hi j hj
    rw [mem_Ici] at hi
    rw [mem_Ioi] at hj ⊢
    omega)
  have hzero := hu.avg_mul_exp hQ
  rw [mul_assoc] at hzero
  rw [show P * star (W * NormedSpace.exp Q) =
      star (star P * (W * NormedSpace.exp Q)) by rw [star_mul (star P), star_star, mul_comm],
    avg_star, hzero, map_zero]

theorem Above.mean_zero {F : Wave} {B : ℤ} (hF : Above B F) (hB : 0 ≤ B) :
    avg F = 0 := by
  have h := hF 1 (.one hB)
  simpa using h

theorem Above.coeff_zero {F : Wave} {B n : ℤ} (hF : Above B F) (hn : n ≤ B) :
    fourierCoeff F n = 0 := by
  have h := hF (fourier n) (.single hn)
  rw [coeff_eq, ← star_fourier, show star (fourier n : Wave) * F =
      star (fourier n * star F) by rw [star_mul, star_star, mul_comm],
    avg_star, h, map_zero]

end
end SemigroupLimits
