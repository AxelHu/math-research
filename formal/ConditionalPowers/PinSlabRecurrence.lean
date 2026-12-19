import ConditionalPowers.PinSlabStep
import ConditionalPowers.PinSlabSeparation
import ConditionalPowers.StoppedDoubleDeletion

/-! A power law for any finite affine decomposition with uniform escape.
No separation of the maps is required. -/
noncomputable section
namespace ConditionalPowers.PinSlab
open MeasureTheory Set StoppedDoubleDeletion
open scoped ENNReal

variable {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] in
theorem mixture_real (μ : Measure X) [IsProbabilityMeasure μ]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (F : I → X → X) (hf : ∀ i, Measurable (F i))
    (h : μ = mixture p μ F) {S : Set X} (hS : MeasurableSet S) :
    μ.real S = ∑ i, p i * μ.real (F i ⁻¹' S) := by
  have he : μ S = ∑ i, ENNReal.ofReal (p i) * μ (F i ⁻¹' S) := by
    apply (congrArg (fun ν : Measure X => ν S) h).trans
    simp only [mixture, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (hf _) hS]
  rw [Measure.real, he, ENNReal.toReal_sum (fun i _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp i)]
    rfl

omit [MeasurableSpace X] [BorelSpace X] in
theorem leaves {L : X →L[ℝ] ℝ} (hL : ‖L‖ = 1) {c δ : ℝ} {z b v : X}
    (hz : 3*δ < |L z-c|) (hb : ‖z-b‖ ≤ δ) (hv : ‖v‖ ≤ δ) :
    δ < |L (b+v) - c| := by
  have h₁ := L.le_opNorm (z-(b+v))
  rw [hL,one_mul, map_sub, Real.norm_eq_abs, ← sub_sub] at h₁
  have h₂ := norm_sub_le (z-b) v
  linarith [abs_sub_le (L z) (L (b+v)) c]

variable [FiniteDimensional ℝ X]

/-- For each slab the omitted positive-weight component may be different.
The same exponent and constant work for all unit rows and all centers. -/
theorem recurrence (μ : Measure X) [IsProbabilityMeasure μ]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (b : I → X) (A : I → X →L[ℝ] X)
    (hA : ∀ i, 0 < p i → Function.Surjective (A i))
    (hm : μ = mixture p μ (fun i x => b i + A i x))
    {δ : ℝ} (hd : 0 < δ)
    (escape : ∀ L : X →L[ℝ] ℝ, ‖L‖ = 1 → ∀ c : ℝ,
      ∃ i, 0 < p i ∧ ∀ᵐ x ∂μ, δ < |L (b i + A i x) - c|) :
    ∃ S α : ℝ, 0 < S ∧ 0 < α ∧
      ∀ L : X →L[ℝ] ℝ, ‖L‖ = 1 → ∀ c r : ℝ, 0 < r →
        μ {x | |L x - c| ≤ r} ≤ ENNReal.ofReal (S*r^α) := by
  obtain ⟨ε,he,he',hmin⟩ := positive_min p
  obtain ⟨ρ,hr,hr',hρ⟩ := expansion p A hA
  let J := {L : X →L[ℝ] ℝ // ‖L‖ = 1} × ℝ
  let f := fun (j : J) (r : ℝ) => μ.real (slab j.1.val j.2 r)
  have ht : ∀ j r, f j r ≤ 1 := fun _ _ => measureReal_le_one
  have step : ∀ r : ℝ, 0 < r → r ≤ δ → ∀ B : ℝ, 0 ≤ B →
      (∀ j, f j (r/ρ) ≤ B) → ∀ j, f j r ≤ (1-ε)*B := by
    rintro r hpos hsmall B hB h ⟨⟨L,hL⟩,c⟩
    obtain ⟨i,hi,hout⟩ := escape L hL c
    let F := fun i x => b i + A i x
    have hf : ∀ i, Measurable (F i) := fun i => (continuous_const.add (A i).continuous).measurable
    have hS : MeasurableSet (slab L c r) :=
      measurableSet_le (L.continuous.sub continuous_const).abs.measurable measurable_const
    change μ.real (slab L c r) ≤ _
    rw [mixture_real μ p hp F hf hm hS]
    refine pay _ _ hp hs hB ?_ i (hmin _ hi) ?_
    · intro j hj
      obtain ⟨R,hR,t,hsub⟩ := pullback (L:=L) (A:=A j) (b j) c hpos.le hr (hρ j hj L hL)
      exact (measureReal_mono hsub).trans (h (⟨R,hR⟩,t))
    · have hz : μ (F i ⁻¹' slab L c r) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hout] with x hx
        exact not_le.mpr (hsmall.trans_lt hx)
      simp [Measure.real, hz]
  obtain ⟨S,α,hS,hα,H⟩ := power_rate f ht hd hr hr' he he' step
  refine ⟨S,α,hS,hα,?_⟩
  intro L hL c r hpos
  have h := ENNReal.ofReal_le_ofReal (H (⟨L,hL⟩,c) r hpos)
  simpa only [f,slab,Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

#print axioms recurrence
end ConditionalPowers.PinSlab
