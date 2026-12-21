import CriticalAbsorption.Generation
import CriticalAbsorption.Budget

/-!
# Survival from the summable family bound

The lower bound is quantitative. We use continuity of probability
from above in place of convergence of the martingale. The conclusion
is about the intersection of the specified decreasing alive events.
-/

namespace CriticalAbsorption

open MeasureTheory Filter Set Topology

noncomputable section

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ]
  {W : ℕ → Ω → ℝ} {a : ℕ → ℝ}

theorem surviving_mass {X : Ω → ℝ} {B : ℝ} (hB : 0 < B)
    (hi : Integrable X μ) (hm : ∫ ω, X ω ∂μ = 1)
    (hs : Integrable (fun ω ↦ X ω ^ 2) μ)
    (hb : (∫ ω, X ω ^ 2 ∂μ) ≤ B)
    {A : Set Ω} (hA : MeasurableSet A) (hx : ∀ᵐ ω ∂μ, ω ∉ A → X ω = 0) :
    1 / B ≤ μ.real A := by
  have hc : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hA
  have hl : (∫ ω, (2*B) * X ω ∂μ) ≤
      ∫ ω, B^2 * A.indicator (1 : Ω → ℝ) ω + X ω ^ 2 ∂μ := by
    apply integral_mono_ae (hi.const_mul _) ((hc.const_mul _).add hs)
    filter_upwards [hx] with ω hω
    rw [Pi.add_apply]
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h,Pi.one_apply]
      linarith [sq_nonneg (X ω - B)]
    · simp only [hω h,indicator_of_notMem h]
      norm_num
  rw [integral_const_mul, hm, integral_add (hc.const_mul _) hs, integral_const_mul,
    integral_indicator_one hA] at hl
  rw [div_le_iff₀ hB]
  apply le_of_mul_le_mul_left _ hB
  linarith

variable [IsProbabilityMeasure ν]

theorem GenerationLaw.survival (H : GenerationLaw μ ν W a)
    (hn : ∀ n, 0 ≤ a n) (ha : Summable a)
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (hd : Antitone A)
    (hW : ∀ n, ∀ᵐ ω ∂μ, ω ∉ A n → W n ω = 0) :
    1 / (1 + ∑' i, a i) ≤ μ.real (⋂ n, A n) := by
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hA n).nullMeasurableSet)
    hd ⟨0,measure_ne_top _ _⟩
  have hr : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 (μ.real (⋂ n, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  apply ge_of_tendsto hr
  filter_upwards with n
  obtain ⟨hi,hm,hs,hb⟩ := H.moments n
  have hsum := ha.sum_le_tsum (Finset.range n) (fun i _ ↦ hn i)
  have hp : 0 ≤ ∑' i, a i := tsum_nonneg hn
  exact surviving_mass (by positivity) hi hm hs (hb.trans (by linarith)) (hA n) (hW n)

open Hierarchy

/-- Index n in a and in the budget refers to the transition from n
to n+1. A finite initial exceptional segment is allowed. -/
theorem GenerationLaw.survival_of_budget (H : GenerationLaw μ ν W a)
    (hn : ∀ n, 0 ≤ a n)
    (r : ℕ) (I : ℝ → ℝ) (hI : ∀ᶠ x in atTop, HasDerivAt I (rate r x) x)
    {h α : ℝ} (hh : 0 < h) (ha : α < 1) (K : ℝ)
    (hb : ∀ᶠ n in atTop, a n ≤ budget r I h K α (n+1))
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (hd : Antitone A)
    (hW : ∀ n, ∀ᵐ ω ∂μ, ω ∉ A n → W n ω = 0) :
    0 < μ (⋂ n, A n) := by
  have hc := (summable_nat_add_iff 1).mpr (budget_summable r I hI hh ha K)
  have hs : Summable a := by
    apply Summable.of_norm_bounded_eventually hc
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hb] with n hn'
    rw [Real.norm_eq_abs,abs_of_nonneg (hn n)]
    exact hn'
  have hp : 0 ≤ ∑' i, a i := tsum_nonneg hn
  have hq : 0 < μ.real (⋂ n, A n) :=
    lt_of_lt_of_le (by positivity) (H.survival hn hs A hA hd hW)
  exact (ENNReal.toReal_pos_iff.mp hq).1

end

end CriticalAbsorption
