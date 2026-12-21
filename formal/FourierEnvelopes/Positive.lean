import FourierEnvelopes.Circle
import SemigroupLimits.GapDensity

/-!
# Positive polynomial transfer

A support bound on the Hermite degrees gives a common power B^D for
the pointwise errors. A coercive lower bound absorbs those errors.
Taking the real part on the circle allows arbitrary complex coefficients.
-/

namespace FourierEnvelopes

noncomputable section
open Finset SemigroupLimits
open scoped Classical ComplexConjugate

variable {I A : Type*} [Fintype I] [Fintype A]
variable {n : ℕ} {R : Finset ℚ} {S : Set ℤ} {k : A → ℤ}

structure Word (A : Type*) where
  degree : ℕ
  positive : 0 < degree
  weights : Fin degree → A → ℂ

variable (P : I → Word A) (c : I → ℂ) (δ : ℝ)

def polynomial (k : A → ℤ) : Wave :=
  ∑ i, c i • wave k (P i).weights

def mainTerm (d : A) (k : A → ℤ) (t : Point) : ℂ :=
  ∑ i, c i * wick d k (phased k (P i).weights t)

def cost (R : Finset ℚ) : ℝ :=
  ∑ i, ‖c i‖ * errorConstant (Fin (P i).degree) R * δ

def peak (R : Finset ℚ) : ℝ :=
  ∑ i, ‖c i‖ * (multiplicity (Fin (P i).degree) R * δ^(P i).degree)

structure Prepared (n : ℕ) (P : I → Word A) (δ : ℝ) : Prop where
  capacity : ∀ i, 2 * (P i).degree ≤ n
  unit : ∀ i j, ∑ a, ‖(P i).weights j a‖^2 ≤ 1
  nonneg : 0 ≤ δ
  bound : ∀ i j a, ‖(P i).weights j a‖ ≤ δ

theorem polynomial_zero (hn : ∀ a, k a ≠ 0) :
    avg (polynomial P c k) = 0 := by
  rw [polynomial, avg_sum]
  apply sum_eq_zero
  intro i _
  letI : Nonempty (Fin (P i).degree) := ⟨⟨0, (P i).positive⟩⟩
  rw [avg_smul, wave_zero hn, mul_zero]

theorem polynomial_peak (hR : Ratios n S R) (h₀ : 0 ∈ S) (hk : ∀ a, k a ∈ S)
    (hk' : ∀ a, -k a ∈ S) (hn : ∀ a, k a ≠ 0) (hi : Function.Injective k)
    (hp : Prepared n P δ) (l : ℤ) :
    ‖fourierCoeff (polynomial P c k) l‖ ≤ peak P c δ R := by
  rw [polynomial, coeff_eq, mul_sum, avg_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [mul_smul_comm, avg_smul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hs : 2 * Fintype.card (Fin (P i).degree) ≤ n := by simpa using hp.capacity i
  simpa only [Fintype.card_fin, coeff_eq] using
    wave_peak hR h₀ hs hk hk' hn hi hp.nonneg (hp.bound i) l

theorem polynomial_error (d : A) (hR : Ratios n S R) (h₀ : 0 ∈ S)
    (hk : ∀ a, k a ∈ S) (hn : ∀ a, k a ≠ 0) (hi : Function.Injective k)
    (hp : Prepared n P δ) (D : ℕ) (hD : ∀ i, (P i).degree ≤ D)
    (t : Point) (B : ℝ) (hB : 1 ≤ B) (hs : ∀ i j, ‖poly k ((P i).weights j) t‖ ≤ B) :
    ‖polynomial P c k t - mainTerm P c d k t‖ ≤ cost P c δ R * B^D := by
  rw [polynomial, ContinuousMap.sum_apply, mainTerm, ← sum_sub_distrib, cost, sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, wave_apply]
  have hs' : Fintype.card (Fin (P i).degree) ≤ n := by
    rw [Fintype.card_fin]
    have := hp.capacity i
    omega
  have h := wick_bound (v := phased k (P i).weights t) d hR h₀ hs' hk hn hi
    (by simpa only [norm_phased] using hp.unit i) hp.nonneg
    (by simpa only [norm_phased] using hp.bound i) hB
    (by simpa only [poly, ContinuousMap.sum_apply, phased] using hs i)
  rw [Fintype.card_fin] at h
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg (c i))).trans
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (hD i))
  have hδ := hp.nonneg
  unfold errorConstant
  positivity

end
end FourierEnvelopes
