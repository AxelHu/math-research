import RestrictionMoments.Uniform
import RestrictionMoments.SpectrumCost

/-!
# Excision of the largest Fourier coefficients

The only remaining hypothesis on the frequency set is a real Haar moment
estimate with an explicit error proportional to the largest weight.
-/

namespace RestrictionMoments

noncomputable section
open Finset MeasureTheory SemigroupLimits Real Filter
open scoped ComplexConjugate

def HaarEstimate (S : Set ℤ) (D n : ℕ) : Prop :=
  ∀ s : Finset ℤ, (s : Set ℤ) ⊆ S → ∀ w : ↥s → ℂ, (∑ k, ‖w k‖^2) = 1 →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → (∀ k, ‖w k‖ ≤ δ) →
    (∫ x, (poly (fun k : ↥s => k.val) w x).re ^ (2*n) ∂haar) ≤
      pairCost n + exp (D * (n : ℝ)^8) * δ

def normalized (μ : Measure Point) (s : Finset ℤ) (k : ↥s) :=
  (Real.sqrt (restricted μ s) : ℂ)⁻¹ * conj (characterMean μ k.val)

variable {μ : Measure Point} {s : Finset ℤ} {S : Set ℤ} {D n : ℕ}

theorem normalized_poly (μ : Measure Point) (s : Finset ℤ) :
    poly (fun k : ↥s => k.val) (normalized μ s) = testRow μ s := by
  unfold testRow poly
  rw [smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [normalized, term, term, smul_smul]

theorem normalized_norm (μ : Measure Point) (s : Finset ℤ) (k : ↥s) :
    ‖normalized μ s k‖ = (Real.sqrt (restricted μ s))⁻¹ * ‖characterMean μ k.val‖ := by
  rw [normalized, norm_mul, norm_inv, Complex.norm_conj, Complex.norm_of_nonneg (sqrt_nonneg _)]

theorem normalized_total (h : 1 < restricted μ s) :
    ∑ k : ↥s, ‖normalized μ s k‖^2 = 1 := by
  have h₀ := zero_lt_one.trans h
  simp_rw [normalized_norm, mul_pow, inv_pow, sq_sqrt h₀.le]
  rw [← mul_sum]
  have he : restricted μ s = ∑ k : ↥s, ‖characterMean μ k.val‖^2 :=
    sum_subtype s (fun _ => Iff.rfl) _
  rw [← he, inv_mul_cancel₀ h₀.ne']

def cutoff (D n : ℕ) := 2*D*n^8

theorem remaining_peak (h : 1 < restricted μ (s \ heavy μ s (cutoff D n)))
    (k : ↥(s \ heavy μ s (cutoff D n))) :
    ‖normalized μ _ k‖ ≤ exp (-(D * (n : ℝ)^8)) := by
  obtain ⟨hk, ht⟩ := mem_sdiff.mp k.property
  have hm : ‖characterMean μ k.val‖^2 ≤ exp (-(cutoff D n : ℝ)) :=
    not_lt.mp fun he => ht (mem_filter.mpr ⟨hk, he⟩)
  rw [normalized_norm]
  have hu := one_le_sqrt.mpr h.le
  apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hu)).trans
  refine le_of_sq_le_sq ?_ (exp_pos _).le
  rw [← Real.exp_nat_mul]
  apply hm.trans
  unfold cutoff
  push_cast
  exact le_of_eq (congrArg exp (by ring))

theorem retained_estimate (hp : HaarEstimate S D n) (hs : (s : Set ℤ) ⊆ S)
    (h : 1 < restricted μ (s \ heavy μ s (cutoff D n))) :
    (∫ x, testReal μ (s \ heavy μ s (cutoff D n)) x ^ (2*n) ∂haar) ≤ pairCost n + 1 := by
  have ht : ((s \ heavy μ s (cutoff D n) : Finset ℤ) : Set ℤ) ⊆ S :=
    fun _ hk => hs (mem_sdiff.mp hk).1
  have he := hp _ ht _ (normalized_total h) (exp (-(D * (n : ℝ)^8))) (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (remaining_peak h)
  rw [normalized_poly, ← exp_add, add_neg_cancel, exp_zero] at he
  exact he

theorem excision_size {K ρ : ℝ} (h : Lorentz μ ρ K) (hK : 1 ≤ K) (hn : 0 < n)
    (hD : 2 * (D : ℝ) + log K ≤ n) (s : Finset ℤ) :
    (heavy μ s (cutoff D n)).card ≤ removed n := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hl := h.weak hk.le s (cutoff D n)
  rw [profile, exp_neg, ← div_eq_inv_mul, div_le_iff₀ (exp_pos _)] at hl
  apply Nat.cast_le (α := ℝ) |>.mp
  apply hl.trans
  calc
    K * exp (cutoff D n) = exp (log K + cutoff D n) := by rw [exp_add, exp_log hk]
    _ ≤ exp ((n : ℝ)^9) := by
      apply exp_le_exp.mpr
      unfold cutoff
      push_cast
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have he := mul_le_mul_of_nonneg_right hD (show 0 ≤ (n : ℝ)^8 by positivity)
      have hy := le_mul_of_one_le_right (log_nonneg hK) (one_le_pow₀ hn' (n := 8))
      linarith
    _ ≤ (removed n : ℝ) := Nat.le_ceil _

end
end RestrictionMoments
