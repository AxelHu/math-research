import FourierEnvelopes.Positive

/-!
# A normalized positive analytic sampler

The lower bound is checked against the explicit partial-pairing main
term. It does not assume positivity of the circle lift.
-/

namespace FourierEnvelopes

noncomputable section
open Finset SemigroupLimits
open scoped Classical ComplexConjugate

variable {I A : Type*}

theorem analytic_sum (s : Finset I) (f : I → Wave) (hf : ∀ i, AnalyticWave (f i)) :
    AnalyticWave (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert i s hi ih => rw [sum_insert hi]; exact (hf i).add ih

theorem sym_peak {G : Wave} {K : ℝ} (hg : ∀ l, ‖fourierCoeff G l‖ ≤ K)
    {l : ℤ} (hl : l ≠ 0) : ‖fourierCoeff (perturb G (1/2)) l‖ ≤ K := by
  have h : avg (fourier (-l) * star G) = conj (fourierCoeff G (-l)) := by
    rw [coeff_eq, neg_neg, ← avg_star, star_mul, star_fourier, mul_comm]
  rw [coeff_eq, perturb, mul_add, mul_one, avg_add, avg_fourier,
    if_neg (neg_ne_zero.mpr hl), zero_add, mul_smul_comm, avg_smul, mul_add, avg_add, h,
    norm_mul, Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h₁ := norm_add_le (avg (fourier (-l) * G)) (conj (fourierCoeff G (-l)))
  rw [Complex.norm_conj] at h₁
  have h₂ := hg l
  rw [coeff_eq] at h₂
  linarith [hg (-l)]

variable [Fintype I] [Fintype A]
variable {n D : ℕ} {R : Finset ℚ} {S : Set ℤ} {k : A → ℤ} {δ : ℝ}

variable (P : I → Word A) (c : I → ℂ)

theorem polynomial_analytic (k : A → ℤ) :
    AnalyticWave (polynomial P c k) := by
  apply analytic_sum
  intro i
  apply AnalyticWave.smul
  unfold wave
  apply analytic_sum
  intro x
  exact (AnalyticWave.character _).smul _

def sampler (k : A → ℤ) : Wave := perturb (polynomial P c k) (1/2)

theorem positive_sampler (d : A) (hR : Ratios n S R) (h₀ : 0 ∈ S)
    (hk : ∀ a, k a ∈ S) (hk' : ∀ a, -k a ∈ S) (hn : ∀ a, k a ≠ 0)
    (hi : Function.Injective k) (hp : Prepared n P δ)
    (hD : ∀ i, (P i).degree ≤ D)
    (hc : ∀ t : Point, ∃ B : ℝ, 1 ≤ B ∧
      (∀ i j, ‖poly k ((P i).weights j) t‖ ≤ B) ∧
      cost P c δ R * B^D < 1 + (mainTerm P c d k t).re) :
    AnalyticWave (sampler P c k) ∧ avg (sampler P c k) = 1 ∧
    (∀ t, ∃ y : ℝ, 0 < y ∧ sampler P c k t = y) ∧
    ∀ l : ℤ, l ≠ 0 → ‖fourierCoeff (sampler P c k) l‖ ≤ peak P c δ R := by
  have ha := polynomial_analytic P c k
  refine ⟨.add .one ((ha.add ha.conjugate).smul _), ?_, ?_,
    fun _ hl => sym_peak (polynomial_peak P c δ hR h₀ hk hk' hn hi hp) hl⟩
  · simp [sampler, perturb, polynomial_zero P c hn]
  · intro t
    obtain ⟨B, hB, hs, hpos⟩ := hc t
    have herr := polynomial_error P c δ d hR h₀ hk hn hi hp D hD t B hB hs
    have he := (Complex.abs_re_le_norm _).trans herr
    rw [Complex.sub_re] at he
    exact ⟨_, by linarith [(abs_le.mp he).1], perturb_value _ _ _⟩

end
end FourierEnvelopes
