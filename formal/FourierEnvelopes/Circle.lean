import FourierEnvelopes.Wick
import FourierEnvelopes.Multiplicity
import FourierEnvelopes.Pair
import SemigroupLimits.FiniteSupport

/-!
# Reduced words as circle polynomials

The reduced lift has zero Haar mean, bounded individual Fourier
coefficients and a quantitative pointwise Wick approximation.
-/

namespace FourierEnvelopes

noncomputable section
open Finset SemigroupLimits
open scoped Classical

variable {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A]
variable (k : A → ℤ) (v : J → A → ℂ)

def wave : Wave :=
  ∑ x : J → A with Reduced (k ∘ x), term (∑ i, k (x i)) (∏ i, v i (x i))

def phased (t : Point) (i : J) (a : A) : ℂ := term (k a) (v i a) t

omit [Fintype J] [DecidableEq J] [Fintype A] in
theorem norm_phased (t : Point) (i : J) (a : A) :
    ‖phased k v t i a‖ = ‖v i a‖ := by
  rw [phased, term, ContinuousMap.smul_apply, norm_smul, fourier_apply, Circle.norm_coe, mul_one]

omit [Fintype J] [Fintype A] in
theorem term_product (s : Finset J) (x : J → A) :
    term (∑ i ∈ s, k (x i)) (∏ i ∈ s, v i (x i)) = ∏ i ∈ s, term (k (x i)) (v i (x i)) := by
  induction s using Finset.induction_on with
  | empty => simp [term, char_zero]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, prod_insert hi, ← ih, term_mul]

theorem wave_apply (t : Point) :
    wave k v t = lifted k (phased k v t) := by
  unfold wave lifted phased
  simp_rw [term_product, ContinuousMap.sum_apply, ContinuousMap.prod_apply]

theorem wave_coeff (l : ℤ) :
    fourierCoeff (wave k v) l =
      ∑ x : J → A with Reduced (k ∘ x) ∧ ∑ i, k (x i) = l, ∏ i, v i (x i) := by
  rw [wave, coeff_eq, mul_sum, ← avgCLM_apply, map_sum, ← filter_filter]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro x _
  exact term_coeff (∑ i, k (x i)) l _

variable {k v}
variable {n : ℕ} {R : Finset ℚ} {S : Set ℤ} {δ : ℝ}

theorem wave_zero [Nonempty J] (hn : ∀ a, k a ≠ 0) (v : J → A → ℂ) :
    avg (wave k v) = 0 := by
  have h := wave_coeff k v 0
  rw [coeff_eq, neg_zero, char_zero, one_mul] at h
  rw [h]
  apply sum_eq_zero
  intro x hx
  obtain ⟨_, hr, hz⟩ := mem_filter.mp hx
  obtain ⟨i⟩ := ‹Nonempty J›
  exact (hn _ (hr univ hz i (mem_univ _))).elim

theorem wave_peak (hR : Ratios n S R) (h₀ : 0 ∈ S)
    (hsize : 2 * Fintype.card J ≤ n) (hk : ∀ a, k a ∈ S)
    (hk' : ∀ a, -k a ∈ S) (hn : ∀ a, k a ≠ 0) (hi : Function.Injective k)
    (hδ : 0 ≤ δ) (hm : ∀ i a, ‖v i a‖ ≤ δ) (l : ℤ) :
    ‖fourierCoeff (wave k v) l‖ ≤ multiplicity J R * δ^Fintype.card J := by
  let X : Finset (J → A) := {x : J → A | Reduced (k ∘ x) ∧ ∑ i, k (x i) = l}
  have hc : X.card ≤ multiplicity J R := representation_bound hR h₀ hsize hk hk' hn hi l
  rw [wave_coeff]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _x ∈ X, δ^Fintype.card J := by
      refine sum_le_sum fun x _ => ?_
      rw [norm_prod]
      exact (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hm i (x i))).trans
        (by simp)
    _ = X.card * δ^Fintype.card J := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hδ _)

/-- Full finite transfer for arbitrary signed positions. The complex row
sums are evaluated at the same point as the lifted wave. -/
theorem circle_transfer [Nonempty J] (d : A) (hR : Ratios n S R) (h₀ : 0 ∈ S)
    (hsize : 2 * Fintype.card J ≤ n) (hk : ∀ a, k a ∈ S)
    (hk' : ∀ a, -k a ∈ S) (hn : ∀ a, k a ≠ 0) (hi : Function.Injective k)
    (hv : ∀ i, ∑ a, ‖v i a‖^2 ≤ 1) (hδ : 0 ≤ δ) (hm : ∀ i a, ‖v i a‖ ≤ δ) :
    avg (wave k v) = 0 ∧
    (∀ l : ℤ, ‖fourierCoeff (wave k v) l‖ ≤ multiplicity J R * δ^Fintype.card J) ∧
    ∀ t : Point, ∀ B : ℝ, 1 ≤ B → (∀ i, ‖poly k (v i) t‖ ≤ B) →
      ‖wave k v t - wick d k (phased k v t)‖ ≤ errorConstant J R * δ * B^Fintype.card J := by
  refine ⟨wave_zero hn _, wave_peak hR h₀ hsize hk hk' hn hi hδ hm, ?_⟩
  intro t B hB hs
  rw [wave_apply]
  apply wick_bound d hR h₀ (by omega) hk hn hi _ hδ _ hB
  · intro i
    simpa only [poly, ContinuousMap.sum_apply, phased] using hs i
  · intro i
    simpa only [norm_phased] using hv i
  · intro i a
    simpa only [norm_phased] using hm i a

end
end FourierEnvelopes
