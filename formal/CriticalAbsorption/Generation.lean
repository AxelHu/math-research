import CriticalAbsorption.Families

/-!
# Refreshing the next generation

A realization is sampled under μ and the randomness of the next
generation is refreshed from ν. The refresh map preserves the law
of the realization. We derive both moments, including integrability,
without assuming a second moment of the number of children.
-/

namespace CriticalAbsorption

open MeasureTheory Filter Set

noncomputable section

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  {R : Ω × Ξ → Ω}

private theorem lift_integral (hR : MeasurePreserving R (μ.prod ν) μ)
    {f g : Ω → ℝ} (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω) (hg : Integrable g μ)
    (hi : ∀ᵐ ω ∂μ, Integrable (fun z ↦ f (R (ω,z))) ν ∧
      (∫ z, f (R (ω,z)) ∂ν) ≤ g ω) :
    Integrable f μ ∧ (∫ ω, f ω ∂μ) = ∫ ω, ∫ z, f (R (ω,z)) ∂ν ∂μ ∧
      (∫ ω, f ω ∂μ) ≤ ∫ ω, g ω ∂μ := by
  have hm : AEStronglyMeasurable (f ∘ R) (μ.prod ν) :=
    (hf.comp hR.measurable).aestronglyMeasurable
  have hp : Integrable (f ∘ R) (μ.prod ν) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨hi.mono fun _ h ↦ h.1, hg.mono' hm.norm.integral_prod_right' ?_⟩
    filter_upwards [hi] with ω h
    simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hn _)]
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ hn _)]
    exact h.2
  have he : (∫ ω, f ω ∂μ) = ∫ ω, ∫ z, f (R (ω,z)) ∂ν ∂μ := by
    calc
      _ = ∫ ω, f ω ∂Measure.map R (μ.prod ν) := by rw [hR.map_eq]
      _ = ∫ v, f (R v) ∂μ.prod ν :=
        integral_map hR.measurable.aemeasurable hf.aestronglyMeasurable
      _ = _ := integral_prod _ hp
  refine ⟨(hR.integrable_comp hf.aestronglyMeasurable).mp hp,he,?_⟩
  rw [he]
  exact integral_mono_ae hp.integral_prod_left hg (hi.mono fun _ h ↦ h.2)

theorem refresh_moments (hR : MeasurePreserving R (μ.prod ν) μ)
    {W X : Ω → ℝ} {a : ℝ}
    (hX : Measurable X) (hn : ∀ ω, 0 ≤ X ω)
    (hw : Integrable W μ) (hm : ∫ ω, W ω ∂μ = 1)
    (hs : Integrable (fun ω ↦ W ω ^ 2) μ)
    (hf : ∀ᵐ ω ∂μ, FamilyLaw ν (fun z ↦ X (R (ω,z))) (W ω) a) :
    Integrable X μ ∧ (∫ ω, X ω ∂μ) = 1 ∧
    Integrable (fun ω ↦ X ω ^ 2) μ ∧
      (∫ ω, X ω ^ 2 ∂μ) ≤ (∫ ω, W ω ^ 2 ∂μ) + a := by
  have h := hf.mono (fun _ h ↦ h.moments)
  obtain ⟨hxi,hxe,_⟩ := lift_integral hR hX hn hw
    (h.mono fun _ h ↦ ⟨h.1, h.2.1.le⟩)
  obtain ⟨hsi,_,hse⟩ := lift_integral hR (hX.pow_const 2) (fun _ ↦ sq_nonneg _)
    (hs.add (hw.const_mul a)) (h.mono fun _ h ↦ h.2.2)
  refine ⟨hxi, hxe.trans ((integral_congr_ae (h.mono fun _ h ↦ h.2.1)).trans hm),hsi,?_⟩
  simp only [Pi.add_apply] at hse
  rw [integral_add hs (hw.const_mul a), integral_const_mul, hm, mul_one] at hse
  exact hse

structure GenerationLaw (μ : Measure Ω) (ν : Measure Ξ) (W : ℕ → Ω → ℝ)
    (a : ℕ → ℝ) where
  refresh : ℕ → Ω × Ξ → Ω
  preserves : ∀ n, MeasurePreserving (refresh n) (μ.prod ν) μ
  start : ∀ ω, W 0 ω = 1
  measurable : ∀ n, Measurable (W n)
  nonnegative : ∀ n ω, 0 ≤ W n ω
  family : ∀ n, ∀ᵐ ω ∂μ,
    FamilyLaw ν (fun z ↦ W (n+1) (refresh n (ω,z))) (W n ω) (a n)

theorem GenerationLaw.moments {W : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    (H : GenerationLaw μ ν W a) (n : ℕ) :
    Integrable (W n) μ ∧ (∫ ω, W n ω ∂μ) = 1 ∧
    Integrable (fun ω ↦ W n ω ^ 2) μ ∧
    (∫ ω, W n ω ^ 2 ∂μ) ≤ 1 + ∑ j ∈ Finset.range n, a j := by
  induction n with
  | zero =>
    have he : W 0 = fun _ ↦ 1 := funext H.start
    simp [he]
  | succ n ih =>
    obtain ⟨hi,hm,hs,hb⟩ := refresh_moments (H.preserves n) (H.measurable (n+1))
      (H.nonnegative (n+1)) ih.1 ih.2.1 ih.2.2.1 (H.family n)
    refine ⟨hi,hm,hs,hb.trans ?_⟩
    rw [Finset.sum_range_succ,← add_assoc]
    exact add_le_add_left ih.2.2.2 _

end

end CriticalAbsorption
