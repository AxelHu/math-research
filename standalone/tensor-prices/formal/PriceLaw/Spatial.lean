module

public import PriceLaw.Support
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Spatial comparison, stationarity, and the comparison-law conclusion. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Law

open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → ℝ} {b : ℝ}


theorem spatial_error (K lam : ℝ) (hl : 0 < lam) :
    Tendsto (fun n : ℕ => K * (lam * log (2+((n:ℝ)+1)/lam) / ((n:ℝ)+1)))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ht := tendsto_atTop_add_const_left atTop 2 (hn.atTop_div_const hl)
  have hz := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hs : Tendsto (fun n : ℕ => 2 * lam / ((n:ℝ)+1) + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using ((tendsto_const_nhds (x := 2 * lam)).div_atTop hn).add_const 1
  have h := (hz.mul hs).const_mul K
  rw [zero_mul, mul_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  change K * (log (2+((n:ℝ)+1)/lam) / (2+((n:ℝ)+1)/lam) *
    (2*lam/((n:ℝ)+1)+1)) = _
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hd : 0 < 2+((n:ℝ)+1)/lam := by positivity
  field_simp

/-- The lower bound is imposed on a finite sum of translated samples.
The upper bound is needed only at the test placement. -/
theorem support_saturation [TopologicalSpace X]
    {T : Type*} (τ : ℕ → T → X → X) (S : ℕ → Finset T) (K lam : ℝ)
    (hl : 0 < lam) (hc : Continuous f) (hi : Integrable f μ)
    (hp : ∀ n i, MeasurePreserving (τ n i) μ μ)
    (hne : ∀ n, (S n).Nonempty)
    (h : ∀ n, ∀ᵐ x ∂μ, (S n).card *
      (b - K * (lam * log (2+((n:ℝ)+1)/lam) / ((n:ℝ)+1))) ≤
      ∑ i ∈ S n, f (τ n i x))
    (hu : ∀ᵐ x ∂μ, f x ≤ b) {x : X} (hx : x ∈ μ.support) : f x = b :=
  rigid hc hi hu (mean_of_spatial τ S _ (spatial_error K lam hl) hi hp hne h) hx

end Law
end PhasePrices
