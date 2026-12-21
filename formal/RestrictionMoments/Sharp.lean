import RestrictionMoments.Excision

/-!
# The upper restriction theorem from the arithmetic Haar estimate
-/

namespace RestrictionMoments

noncomputable section
open Finset MeasureTheory SemigroupLimits Real Filter

variable {I : Type*} (μ : I → Measure Point) [∀ i, IsProbabilityMeasure (μ i)]
    {S : Set ℤ} {D : ℕ} {K ρ ε : ℝ}

theorem sharp_scale (hr : 0 < ρ) (hK : 1 ≤ K)
    (hμ : ∀ i, Lorentz (μ i) ρ K)
    (hS : ∀ᶠ n in atTop, HaarEstimate S D n) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (i : I) (s : Finset ℤ), eligible S N s →
      restricted (μ i) s ≤ (ρ+ε) * scale N := by
  have hn := order_top hr
  have hd := removed_ratio hr
  have hr' : Tendsto (fun N : ℕ => (order ρ N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have ht : Tendsto (fun N : ℕ => log (2 * (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp
      (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2) tendsto_natCast_atTop_atTop)
  apply uniform_restriction μ S (a := log (samplerCost ρ K)) (b := ρ)
    (d := fun N => removed (order ρ N)) hr scale_top hn (order_ratio hr) hd _ hε
  filter_upwards [hn.eventually hS, hn.eventually (eventually_gt_atTop 0),
    hr'.eventually (eventually_ge_atTop (2 * (D : ℝ) + log K)),
    removed_smaller hr, ht.eventually (eventually_ge_atTop 1)] with N hN hp hh hs hL
  refine ⟨hs, order_even ρ N, ?_, fun i =>
    (hμ i).power_spectrum (zero_le_one.trans hK) hr.le hL hp⟩
  intro i s he
  refine ⟨heavy (μ i) s (cutoff D (order ρ N)), filter_subset _ _,
    excision_size (hμ i) hK hp hh s, ?_⟩
  exact retained_estimate hN he.1

theorem scale_compare {N : ℕ} (hN : 2 ≤ N) :
    scale N ≤ log (log N) + log 2 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 1 < (N : ℝ) := by linarith
  have hn : 0 < (N : ℝ) := zero_lt_one.trans hp
  rw [scale, log_mul (by norm_num) hn.ne', ← log_mul (log_pos hp).ne' (by norm_num)]
  apply log_le_log (add_pos (log_pos (by norm_num)) (log_pos hp))
  linarith [log_le_log (by norm_num) hN']

/-- Uniform over all samplers in the given Lorentz ball and all eligible
sets of at most `N` frequencies. No Fourier decay assumption is used. -/
theorem sharp_restriction (hr : 0 < ρ) (hK : 1 ≤ K)
    (hμ : ∀ i, Lorentz (μ i) ρ K)
    (hS : ∀ᶠ n in atTop, HaarEstimate S D n) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (i : I) (s : Finset ℤ), (s : Set ℤ) ⊆ S → s.card ≤ N →
      (∑ k ∈ s, ‖∫ x, (fourier k : Wave) x ∂μ i‖ ^ 2) ≤
        (ρ+ε) * log (log N) := by
  have ht : Tendsto (fun N : ℕ => ε/2 * log (log N)) atTop atTop :=
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop
      (half_pos hε)
  filter_upwards [sharp_scale μ hr hK hμ hS (half_pos hε),
    eventually_ge_atTop 2,
    ht.eventually (eventually_ge_atTop ((ρ+ε/2)*log 2))] with N hN hn hL i s hs hc
  apply (hN i s ⟨hs,hc⟩).trans
  apply (mul_le_mul_of_nonneg_left (scale_compare hn) (by positivity : 0 ≤ ρ+ε/2)).trans
  linarith

end
end RestrictionMoments
