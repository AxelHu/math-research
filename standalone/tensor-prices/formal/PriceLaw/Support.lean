module

public import PriceLaw.Broadcast
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-! From spatial comparisons to simultaneous saturation on a measure support. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Law

open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}



/-- A statement for every point of the support, with no countability
assumption on the topology or on a family of evaluations. -/
theorem on_support [TopologicalSpace X] {f : X → ℝ}
    (hc : Continuous f) (ha : f =ᵐ[μ] 0) {x : X} (hx : x ∈ μ.support) :
    f x = 0 := by
  by_contra hn
  have hU : {z | f z ≠ 0} ∈ 𝓝 x := hc.continuousAt.eventually_ne hn
  have hp := (Measure.mem_support_iff_forall x).mp hx _ hU
  have hz : μ {z | f z ≠ 0} = 0 := ae_iff.mp ha
  exact hp.ne' hz

theorem support_zero [TopologicalSpace X] {f : X → ℝ}
    (hc : Continuous f) (hi : Integrable f μ) (hn : 0 ≤ᵐ[μ] f)
    (h : ∫ x, f x ∂μ ≤ 0) {x : X} (hx : x ∈ μ.support) : f x = 0 := by
  apply on_support hc _ hx
  exact (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (h.antisymm (integral_nonneg_of_ae hn))

variable [IsProbabilityMeasure μ] {f : X → ℝ} {b : ℝ}

theorem rigid [TopologicalSpace X] (hc : Continuous f) (hi : Integrable f μ)
    (hu : ∀ᵐ x ∂μ, f x ≤ b) (hl : b ≤ ∫ x, f x ∂μ)
    {x : X} (hx : x ∈ μ.support) : f x = b := by
  have h := support_zero (f := fun x => b - f x) (continuous_const.sub hc)
    ((integrable_const b).sub hi)
    (hu.mono fun _ he => sub_nonneg.mpr he) ?_ hx
  · exact (sub_eq_zero.mp h).symm
  rw [integral_sub (integrable_const b) hi]
  simpa only [integral_const, probReal_univ, one_smul] using sub_nonpos.mpr hl

/-- Quantitative form for a nonzero reading cost J. -/
theorem deviation {J : ℝ} (hi : Integrable f μ)
    (h : ∀ᵐ x ∂μ, f x ≤ b + J) (hl : b ≤ ∫ x, f x ∂μ) :
    ∫ x, |f x - b| ∂μ ≤ 2 * J := by
  have hJ : 0 ≤ J := by
    have hn := integral_mono_ae hi (integrable_const (b+J)) h
    simp at hn
    linarith
  have hle : ∀ᵐ x ∂μ, |f x - b| ≤ (2 * J + b) - f x := by
    filter_upwards [h] with x hx
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine (integral_mono_ae (hi.sub (integrable_const b)).abs
    ((integrable_const (2*J+b)).sub hi) hle).trans ?_
  change (∫ x, 2*J+b-f x ∂μ) ≤ _
  rw [integral_sub (integrable_const (2*J+b)) hi]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- The averaging family can depend on the scale. No assumption that
the sampled price is itself invariant under a shift. -/
theorem mean_of_spatial {T : Type*} (τ : ℕ → T → X → X)
    (S : ℕ → Finset T) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hi : Integrable f μ) (hp : ∀ n i, MeasurePreserving (τ n i) μ μ)
    (hne : ∀ n, (S n).Nonempty)
    (h : ∀ n, ∀ᵐ x ∂μ, (S n).card * (b - e n) ≤ ∑ i ∈ S n, f (τ n i x)) :
    b ≤ ∫ x, f x ∂μ := by
  rw [← sub_zero b]
  apply le_of_tendsto (tendsto_const_nhds.sub he)
  apply Eventually.of_forall
  intro n
  have hcard : 0 < ((S n).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hne n))
  have h₁ : ∀ i ∈ S n, Integrable (fun x => f (τ n i x)) μ :=
    fun i _ => ((hp n i).integrable_comp hi.aestronglyMeasurable).mpr hi
  have h₂ : ∀ i, (∫ x, f (τ n i x) ∂μ) = ∫ x, f x ∂μ := by
    intro i
    have hm : AEStronglyMeasurable f (μ.map (τ n i)) := by
      rw [(hp n i).map_eq]
      exact hi.aestronglyMeasurable
    rw [← integral_map (hp n i).measurable.aemeasurable hm, (hp n i).map_eq]
  have hm := integral_mono_ae (integrable_const _) (integrable_finsetSum (S n) h₁) (h n)
  rw [integral_finsetSum (S n) h₁] at hm
  simp only [integral_const,probReal_univ,one_smul,h₂,Finset.sum_const,nsmul_eq_mul] at hm
  exact (mul_le_mul_iff_right₀ hcard).mp hm

end Law
end PhasePrices
