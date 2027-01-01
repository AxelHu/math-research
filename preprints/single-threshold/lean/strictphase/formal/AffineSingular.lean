import LetterImages
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory

namespace Row

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    {ν μ : Measure E} [ν.IsAddHaarMeasure]

theorem affine_volume (A : E →ₗ[ℝ] E) (b : E) (K : Set E) :
    ν.real ((fun x => A x + b) '' K) = |A.det| * ν.real K := by
  have him : (fun x => A x + b) '' K = (fun x => x+b) '' (A '' K) :=
    (Set.image_image (fun x : E => x+b) (fun x : E => A x) K).symm
  rw [him, Measure.real, Set.image_add_right, measure_preimage_add_right,
    ν.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

/-- Critical full-rank singularity. Stationarity is stated directly on Borel sets.
    No restriction on the translations, no separation and no common support
    assumption. Even the existence of the invariant probability is enough. -/
theorem singular_affine [Fintype I] [IsProbabilityMeasure μ]
    {p : I → ℝ} (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (A : I → E →ₗ[ℝ] E) (b : I → E)
    (hd : ∀ i, (A i).det ≠ 0)
    (hc : ∑ i, p i * (Real.log |(A i).det| - Real.log (p i)) = 0)
    (hn : ∃ i, |(A i).det| ≠ p i)
    (hs : ∀ L, MeasurableSet L →
      μ.real L = ∑ i, p i * μ.real ((fun x => A i x + b i) ⁻¹' L)) :
    μ ⟂ₘ ν := by
  have hlog : ∃ i, Real.log |(A i).det| - Real.log (p i) ≠ 0 := by
    obtain ⟨i,hi⟩ := hn
    refine ⟨i, fun he => hi ?_⟩
    have h := congrArg Real.exp (sub_eq_zero.mp he)
    rwa [Real.exp_log (abs_pos.mpr (hd i)), Real.exp_log (hp i)] at h
  apply singular hp h1 hc hlog (fun i x => A i x + b i)
    (fun i => (A i).continuous_of_finiteDimensional.add continuous_const) hs
  intro i K _
  rw [affine_volume, Real.exp_sub, Real.exp_log (abs_pos.mpr (hd i)), Real.exp_log (hp i),
    mul_div_cancel₀ _ (hp i).ne']

end Row
end FlagRecovery.Barrier
