import VerticalPrediction.Singular

/-!
# Bilinear tests from the row Gram matrix

The proof of the Schur estimate uses absolute row sums and the
Hermitian symmetry of the Gram matrix. No invertibility is required.
-/

namespace VerticalPrediction

open Matrix ComplexConjugate
noncomputable section

variable {R S : Type*} [Fintype R] [Fintype S]

def test (A : Matrix R S ℂ) (x : R → ℂ) (y : S → ℂ) :=
  ∑ r, ∑ s, A r s * x r * y s

def gramBound (A : Matrix R S ℂ) (b : ℝ) :=
  ∀ r, (∑ u, ‖(A * Aᴴ) r u‖) ≤ b ^ 2

def passes (A : Matrix R S ℂ) (b : ℝ) :=
  ∀ (x : R → ℂ) (y : S → ℂ),
    2 * ‖test A x y‖ ≤ b * (energy x + energy y)

lemma energy_cast {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    (energy x : ℂ) = ∑ i, x i * conj (x i) := by
  simp only [energy, Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma gram_expansion (A : Matrix R S ℂ) (x : R → ℂ) :
    (energy (fun s => ∑ r, A r s * x r) : ℂ) =
      ∑ r, ∑ u, (A * Aᴴ) r u * x r * conj (x u) := by
  rw [energy_cast]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
  ring

lemma gram_energy {A : Matrix R S ℂ} {b : ℝ} (h : gramBound A b) (x : R → ℂ) :
    energy (fun s => ∑ r, A r s * x r) ≤ b ^ 2 * energy x := by
  let G := A * Aᴴ
  have hsym (r u : R) : ‖G r u‖ = ‖G u r‖ := by
    have hG : Gᴴ = G := by simp [G]
    calc
      _ = ‖Gᴴ u r‖ := by simp
      _ = _ := by rw [hG]
  have hs : (∑ r, ∑ u, ‖G r u‖ * ‖x r‖ ^ 2) ≤ b ^ 2 * energy x := by
    rw [energy, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h r) (sq_nonneg _)
  have ht : (∑ r, ∑ u, ‖G r u‖ * ‖x u‖ ^ 2) ≤ b ^ 2 * energy x := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) hs
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => by rw [hsym u r]
  calc
    _ = ‖(energy (fun s => ∑ r, A r s * x r) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (energy_nonneg _)]
    _ ≤ ∑ r, ∑ u, ‖G r u * x r * conj (x u)‖ := by
      rw [gram_expansion]
      refine (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ r, ∑ u, (‖G r u‖ * ‖x r‖ ^ 2 + ‖G r u‖ * ‖x u‖ ^ 2) / 2 := by
      refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun u _ => ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      nlinarith [mul_nonneg (norm_nonneg (G r u)) (sq_nonneg (‖x r‖ - ‖x u‖))]
    _ ≤ _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      linarith

lemma gram_passes {A : Matrix R S ℂ} {b : ℝ} (hb : 0 < b) (h : gramBound A b) :
    passes A b := by
  intro x y
  let z (s : S) := ∑ r, A r s * x r
  have he : energy z ≤ b ^ 2 * energy x := gram_energy h x
  have ht : test A x y = ∑ s, z s * y s := by
    rw [test, Finset.sum_comm]
    simp only [z, Finset.sum_mul]
  apply le_of_mul_le_mul_left _ hb
  calc
    _ ≤ b * (2 * ∑ s, ‖z s * y s‖) := by
      rw [ht]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)) hb.le
    _ ≤ ∑ s, (‖z s‖ ^ 2 + b ^ 2 * ‖y s‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [norm_mul]
      nlinarith [sq_nonneg (‖z s‖ - b * ‖y s‖)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      change energy z + b ^ 2 * energy y ≤ _
      linarith

end
end VerticalPrediction
