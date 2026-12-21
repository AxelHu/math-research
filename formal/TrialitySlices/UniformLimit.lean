import TrialitySlices.SpatialCover
import TrialitySlices.Smoothing
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform convergence with the arithmetic and geometric inputs separated

A real increment is represented by a sum of layers tested against a
smoothed measure, up to a controlled approximation error. The hypotheses
bound the number of physical cells and the two-layer integrals. The
conclusion gives uniform convergence on the entire observation family,
with no assumption of bounded densities.
-/

namespace TrialitySlices

open Finset
open scoped RealInnerProductSpace

variable {V R : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedRing R] [NormedAlgebra ℝ R]

/-- The geometric and smoothing data for a single increment at frequency
`2^n`. The count and approximation error use a bound `B` on coarser
levels. One translates `C` to the arithmetic part, and `L` to all constants
in the physical and analytic bounds. -/
def Increment (ι F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : CliffordTrace V R) (P : Roots) (D C L p τ c : ℝ) (m n : ℕ) (B x : ℝ) : Prop :=
  ∃ (s : Finset ι) (v : ι → V) (u : ι → F) (ψ : F) (q S : ℝ),
    0 ≤ q ∧ 1 ≤ S ∧ S ^ (1 + 1 / p) = (2 : ℝ) ^ n ∧ (s.card : ℝ) * q ≤ L * B ∧
    (∀ i ∈ s, ∀ j ∈ s, ⟪u i, u j⟫ ≤ L * S / (1 + S * signDist (v i) (v j)) ^ 2) ∧
    (∀ r, S⁻¹ ≤ r → SpatialCover T P s v C ((p - 1) / 2) q (L * B)
      ((D - 1) / p) c r) ∧
    ‖ψ‖ ≤ L * S ^ ((1 + τ) * (6 - D) / 2) ∧
    |x - ⟪∑ i ∈ s, q • u i, ψ⟫| ≤ L * B * S ^ (1 - m * τ)

variable (ι F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Choose all parameters before choosing the observation family. -/
theorem increment_gain (T : CliffordTrace V R) (P : Roots) {D C α : ℝ}
    (hC : 0 < C) (hD : D ≤ 6) (hα : 0 < α) (hstrict : α < (2 * D - 11) / 4)
    (roth : ∀ t : ℝ, 1 < t → RothFinite P.θ t) :
    ∃ (p τ c : ℝ) (m : ℕ), 3 < p ∧ 0 < τ ∧ 0 < c ∧
      ∀ (L B x : ℝ) (n : ℕ), 0 ≤ L → 0 ≤ B →
      Increment ι F T P D C L p τ c m n B x →
      |x| ≤ cost L ((D - 1) / p) * ((2 : ℝ) ^ (-α)) ^ n * B := by
  obtain ⟨p, τ, m, hp, hτ, _, hb, he, herr⟩ := choose_exponents hD hα hstrict
  have ht : 1 < (p - 1) / 2 := by linarith
  obtain ⟨c, hc, hsum⟩ := arithmetic_layer_energy (ι := ι) (F := F) T P hC
    (zero_le_one.trans ht.le) (roth _ ht)
  refine ⟨p, τ, c, m, hp, hτ, hc, ?_⟩
  intro L B x n hL hB h
  obtain ⟨s, v, u, ψ, q, S, hq, hS, hR, hmass, hpair, hcover, hsmooth, happ⟩ := h
  have energy := hsum s v u q S _ L (L * B) (L * B) hq
    (zero_lt_one.trans_le hS) hb hL (mul_nonneg hL hB) hmass hpair hcover
  exact smoothed_gain hL hB hS hR hb he.le herr.le energy hsmooth happ

/-- Uniform approximation of the limiting densities on an arbitrary index
set. In particular the number of active layers and all the test vectors
may change with the output and with the frequency. -/
theorem uniform_limit (T : CliffordTrace V R) (P : Roots) {D C α : ℝ}
    (hC : 0 < C) (hD : D ≤ 6) (hα : 0 < α) (hstrict : α < (2 * D - 11) / 4)
    (roth : ∀ t : ℝ, 1 < t → RothFinite P.θ t) :
    ∃ (p τ c : ℝ) (m : ℕ), 3 < p ∧ 0 < τ ∧ 0 < c ∧
      ∀ (I : Type*) (f : ℕ → I → ℝ) (L M : ℝ),
      0 ≤ L → 0 ≤ M → (∀ i, f 0 i ≤ M) →
      (∀ (n : ℕ) (B : ℝ), 0 ≤ B → (∀ j ≤ n, ∀ i, f j i ≤ B) →
        ∀ i, Increment ι F T P D C L p τ c m n (1 + B) (f (n + 1) i - f n i)) →
      ∃ (K : ℝ) (g : I → ℝ), 0 ≤ K ∧
        ∀ n i, f n i ≤ K ∧ |f n i - g i| ≤ K * ((2 : ℝ) ^ (-α)) ^ n := by
  obtain ⟨p, τ, c, m, hp, hτ, hc, hgain⟩ :=
    increment_gain ι F T P hC hD hα hstrict roth
  refine ⟨p, τ, c, m, hp, hτ, hc, ?_⟩
  intro I f L M hL hM hstart hinc
  let r := (2 : ℝ) ^ (-α)
  let A := cost L ((D - 1) / p)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  have hA : 0 ≤ A := cost_nonneg hL _
  have hstep : ∀ (n : ℕ) (B : ℝ), 0 ≤ B → (∀ j ≤ n, ∀ i, f j i ≤ B) →
      ∀ i, |f (n + 1) i - f n i| ≤ A * r ^ n * (1 + B) := by
    intro n B hB hf i
    exact hgain L _ _ n hL (by positivity) (hinc n B hB hf i)
  let W := (1 + M) * Real.exp (A * (1 / (1 - r)))
  have hW : 0 ≤ W := by unfold W; positivity
  have hbound : ∀ n i, 1 + f n i ≤ W := by
    apply bootstrap hr.le hr1 hA hM hstart
    intro n B hB hf i
    have h := (le_abs_self _).trans (hstep n B hB hf i)
    linarith
  have hdist : ∀ i, ∀ n, dist (f n i) (f (n + 1) i) ≤ A * (1 + W) * r ^ n := by
    intro i n
    rw [Real.dist_eq, abs_sub_comm, mul_right_comm]
    exact hstep n W hW (fun j _ y ↦ by linarith [hbound j y]) i
  have htend := fun i ↦ cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r (A * (1 + W)) (f := fun n ↦ f n i) hr1 (hdist i))
  choose g hg using htend
  refine ⟨max W (A * (1 + W) / (1 - r)), g, hW.trans (le_max_left _ _), ?_⟩
  intro n i
  refine ⟨le_trans (by linarith [hbound n i] : f n i ≤ W) (le_max_left _ _), ?_⟩
  have h := dist_le_of_le_geometric_of_tendsto r (A * (1 + W)) (f := fun j ↦ f j i)
    hr1 (hdist i) (hg i) n
  rw [Real.dist_eq, ← div_mul_eq_mul_div₀] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.le _))

end TrialitySlices
