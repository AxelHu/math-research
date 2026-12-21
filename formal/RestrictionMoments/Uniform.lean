import RestrictionMoments.Bias
import RestrictionMoments.Asymptotic

/-!
# Uniform reduction to the moment and spectrum estimates
-/

namespace RestrictionMoments

noncomputable section
open Finset MeasureTheory SemigroupLimits Real Filter
open scoped Topology

theorem restricted_le_card (μ : Measure Point) [IsProbabilityMeasure μ] (s : Finset ℤ) :
    restricted μ s ≤ (s.card : ℝ) := by
  have h (k : ℤ) : ‖characterMean μ k‖ ≤ 1 := by
    have h₀ := norm_integral_le_of_norm_le_const (μ := μ) (f := (fourier k : Wave))
      (Filter.Eventually.of_forall (fourier k : Wave).norm_coe_le_norm)
    simpa only [characterMean, fourier_norm, probReal_univ, one_mul] using h₀
  apply (sum_le_sum (s := s) (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (h k) 2)).trans
  simp

variable {I : Type*} (μ : I → Measure Point) (S : Set ℤ)

def eligible (S : Set ℤ) (N : ℕ) (s : Finset ℤ) :=
  (s : Set ℤ) ⊆ S ∧ s.card ≤ N

def values (N : ℕ) : Set ℝ :=
  {0} ∪ {y | ∃ i : I, ∃ s : Finset ℤ, eligible S N s ∧ restricted (μ i) s = y}

def ceiling (N : ℕ) := sSup (values μ S N)

theorem values_nonempty (N : ℕ) : (values μ S N).Nonempty :=
  ⟨0, Or.inl rfl⟩

variable [∀ i, IsProbabilityMeasure (μ i)]

theorem values_bdd (N : ℕ) : BddAbove (values μ S N) := by
  refine ⟨(N : ℝ), ?_⟩
  rintro y (rfl | ⟨i,s,hs,rfl⟩)
  · exact Nat.cast_nonneg _
  · exact (restricted_le_card (μ i) s).trans (Nat.cast_le.mpr hs.2)

theorem ceiling_nonneg (N : ℕ) : 0 ≤ ceiling μ S N :=
  le_csSup (values_bdd μ S N) (Or.inl rfl)

theorem restricted_le_ceiling {N : ℕ} {s : Finset ℤ} (i : I) (hs : eligible S N s) :
    restricted (μ i) s ≤ ceiling μ S N :=
  le_csSup (values_bdd μ S N) (Or.inr ⟨i,s,hs,rfl⟩)

/-- For each finite set discard at most `d` frequencies. A Gaussian moment
upper bound with additive error one is used only if the retained energy
exceeds one. -/
def Retained (N d n : ℕ) : Prop :=
  ∀ (i : I) (s : Finset ℤ), eligible S N s →
    ∃ t ⊆ s, t.card ≤ d ∧ (1 < restricted (μ i) (s \ t) →
      (∫ x, testReal (μ i) (s \ t) x ^ (2*n) ∂haar) ≤ pairCost n + 1)

theorem step_bound {N d n : ℕ} {T : ℝ}
    (hn : 0 < n) (he : Even n) (hR : Retained μ S N d n)
    (hS : ∀ i, SpectrumBound (μ i) ((2*N)^n) (exp T)) :
    ceiling μ S N ≤ ceiling μ S d + (threshold n T + 1) := by
  have h₀ : 0 ≤ threshold n T := by unfold threshold; positivity
  apply csSup_le (values_nonempty μ S N)
  rintro y (rfl | ⟨i,s,hs,rfl⟩)
  · exact add_nonneg (ceiling_nonneg μ S d) (by positivity)
  obtain ⟨t, ht, hc, h⟩ := hR i s hs
  have hd : restricted (μ i) t ≤ ceiling μ S d :=
    restricted_le_ceiling μ S i ⟨Set.Subset.trans (show (t : Set ℤ) ⊆ s from ht) hs.1, hc⟩
  have hpart : restricted (μ i) t + restricted (μ i) (s \ t) = restricted (μ i) s := by
    rw [add_comm]
    exact sum_sdiff ht
  rw [← hpart]
  apply add_le_add hd
  rcases le_or_gt (restricted (μ i) (s \ t)) 1 with hsmall | hlarge
  · exact hsmall.trans (le_add_of_nonneg_left h₀)
  have hsize : (s \ t).card ≤ N := (card_le_card sdiff_subset).trans hs.2
  have hS' : SpectrumBound (μ i) ((2 * (s \ t).card)^n) (exp T) :=
    fun u hu => hS i u (hu.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hsize) n))
  have hpower := restriction_power he (zero_lt_one.trans hlarge)
    (exp_pos T).le hS' (h hlarge)
  exact (optimize hn hpower).trans (le_add_of_nonneg_right zero_le_one)

theorem uniform_restriction {n d : ℕ → ℕ} {J : ℕ → ℝ}
    {ρ a b : ℝ} (hρ : 0 < ρ) (hJ : Tendsto J atTop atTop)
    (hn : Tendsto n atTop atTop)
    (hnJ : Tendsto (fun i => (n i : ℝ) / J i) atTop (𝓝 ρ))
    (hd : Tendsto (fun i => J (d i) / J i) atTop (𝓝 0))
    (h : ∀ᶠ N in atTop, d N < N ∧ Even (n N) ∧ Retained μ S N (d N) (n N) ∧
      ∀ i, SpectrumBound (μ i) ((2*N)^(n N)) (exp (ρ * J N + a + b * log (n N))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (i : I) (s : Finset ℤ), eligible S N s →
      restricted (μ i) s ≤ (ρ+ε) * J N := by
  let T := fun N => ρ * J N + a + b * log (n N)
  have ht := threshold_limit (T := T) hn hnJ (log_budget hn hρ hnJ a b)
  have hi : Tendsto (fun N => 1 / J N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hJ
  have hlim : Tendsto (fun N => (threshold (n N) (T N) + 1) / J N) atTop (𝓝 ρ) := by
    simpa only [add_div, add_zero] using ht.add hi
  have hstep : ∀ᶠ N in atTop,
      d N < N ∧ ceiling μ S N ≤ ceiling μ S (d N) + (threshold (n N) (T N) + 1) := by
    filter_upwards [h, hn.eventually (eventually_gt_atTop 0)] with N hN hp
    exact ⟨hN.1, step_bound μ S hp hN.2.1 hN.2.2.1 hN.2.2.2⟩
  filter_upwards [recursive_sharp hJ hd hlim hstep hε] with N hN i s hs
  exact (restricted_le_ceiling μ S i hs).trans hN

end
end RestrictionMoments
