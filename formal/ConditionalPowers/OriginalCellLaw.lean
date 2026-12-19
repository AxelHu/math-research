import ConditionalPowers.AtomicConvolutionPower
import ConditionalPowers.MeasureLabelEntropy
import ConditionalPowers.StoppedActiveCells
import Mathlib.Tactic

/-! Disintegration at the actual floor event, before removal. -/
noncomputable section
namespace ConditionalPowers.CellPower
open MeasureTheory StoppedActiveCells StoppedCellWeights DyadicEnergy
open scoped ENNReal Classical
variable {X W J V : Type*} [MeasurableSpace X] [Fintype W] [MeasurableSpace W]
  [MeasurableSingletonClass W] [DecidableEq J] [MeasurableSpace V]

theorem push_finite (μ : Measure X) (T : X → W) (hf : Measurable T) (Z : W → V) :
    μ.map (Z ∘ T) = atomic (fun w => μ (T ⁻¹' {w})) Z := by
  have hz := measurable_of_finite Z
  rw [← Measure.map_map hz hf, Measure.map_eq_sum μ T hf, Measure.map_sum hz.aemeasurable,
    Measure.sum_fintype]
  unfold atomic
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Measure.map_smul, Measure.map_dirac' hz]

omit [DecidableEq J] in
theorem measurable_cell (T : X → W) (hf : Measurable T) (lab : W → J) (c : J) :
    MeasurableSet ((lab ∘ T) ⁻¹' {c}) :=
  hf (Set.toFinite (lab ⁻¹' {c})).measurableSet

theorem floor_mass (μ : Measure X) [IsFiniteMeasure μ] (T : X → W) (hf : Measurable T)
    (lab : W → J) (c : J) :
    initial lab (fun w => μ.real (T ⁻¹' {w})) c = μ.real ((lab ∘ T) ⁻¹' {c}) := by
  rw [← MeasureLabelEntropy.sum_measured_fibers μ T hf _ (measurable_cell T hf lab c)]
  unfold initial
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : lab w = c
  · rw [if_pos h, Set.inter_eq_self_of_subset_right]
    exact fun x hx => show lab (T x) = c from (congrArg lab (show T x = w from hx)).trans h
  · have he : (lab ∘ T) ⁻¹' {c} ∩ T ⁻¹' {w} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun x hx => h ((congrArg lab (show T x = w from hx.2)).symm.trans hx.1)
    rw [if_neg h, he, measureReal_empty]

theorem conditional_weight [DecidableEq W] (μ : Measure X) [IsFiniteMeasure μ] (T : X → W) (hf : Measurable T)
    (lab : W → J) (c : J) (hc : 0 < μ.real ((lab ∘ T) ⁻¹' {c})) (bad : Finset W) (w : W) :
    let p := fun i => μ.real (T ⁻¹' {i})
    let h := fun i => if i ∈ bad then 0 else p i
    ((ProbabilityTheory.cond μ ((lab ∘ T) ⁻¹' {c})).restrict (T ⁻¹' (bad : Set W)ᶜ)) (T ⁻¹' {w}) =
      ENNReal.ofReal (kept lab p h c w) := by
  intro p h
  rw [Measure.restrict_apply (hf (measurableSet_singleton _)),
    ProbabilityTheory.cond_apply (measurable_cell T hf lab c)]
  have hm : initial lab p c = _ := floor_mass μ T hf lab c
  unfold kept
  rw [hm]
  by_cases hw : lab w = c ∧ w ∉ bad
  · have he : (lab ∘ T) ⁻¹' {c} ∩ (T ⁻¹' {w} ∩ T ⁻¹' (bad : Set W)ᶜ) = T ⁻¹' {w} := by
      ext x
      change (lab (T x) = c ∧ T x = w ∧ T x ∉ bad) ↔ T x = w
      exact ⟨fun hx => hx.2.1, fun hx => hx.symm ▸ ⟨hw.1, rfl, hw.2⟩⟩
    rw [he, if_pos hw.1, show h w = p w from if_neg hw.2, ENNReal.ofReal_div_of_pos hc]
    simp only [p, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), div_eq_mul_inv]
    rw [mul_comm]
  · have he : (lab ∘ T) ⁻¹' {c} ∩ (T ⁻¹' {w} ∩ T ⁻¹' (bad : Set W)ᶜ) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      apply hw
      have he : T x = w := hx.2.1
      exact ⟨(congrArg lab he).symm.trans hx.1, he ▸ (show T x ∉ bad from hx.2.2)⟩
    rw [he, measure_empty, mul_zero]
    by_cases hL : lab w = c
    · have hh : w ∈ bad := by by_contra hn; exact hw ⟨hL, hn⟩
      simp [hL,h,hh]
    · simp [hL]

theorem conditional_law [DecidableEq W] (μ : Measure X) [IsFiniteMeasure μ] (T : X → W) (hf : Measurable T)
    (lab : W → J) (c : J) (hc : 0 < μ.real ((lab ∘ T) ⁻¹' {c})) (bad : Finset W) (Z : W → V) :
    let p := fun i => μ.real (T ⁻¹' {i})
    let h := fun i => if i ∈ bad then 0 else p i
    let A := active lab h c
    ((ProbabilityTheory.cond μ ((lab ∘ T) ⁻¹' {c})).restrict (T ⁻¹' (bad : Set W)ᶜ)).map (Z ∘ T) =
      atomic (fun i : A => ENNReal.ofReal (kept lab p h c i.val)) (fun i : A => Z i.val) := by
  intro p h A
  rw [push_finite _ T hf Z]
  unfold atomic
  symm
  refine Fintype.sum_of_injective (fun i : A => i.val) Subtype.val_injective _ _ ?_ ?_
  · intro w hw
    dsimp only
    rw [conditional_weight μ T hf lab c hc bad]
    have hwa : w ∉ A := fun hw' => hw ⟨⟨w,hw'⟩,rfl⟩
    have hz : kept lab p h c w = 0 := by
      by_cases hL : lab w = c
      · have hn : h w = 0 := by by_contra hn; exact hwa (StoppedActiveCells.mem.mpr ⟨hL, hn⟩)
        simp [kept,hL,hn]
      · simp [kept,hL]
    change ENNReal.ofReal (kept lab p h c w) • _ = 0
    rw [hz, ENNReal.ofReal_zero, zero_smul]
  · intro i
    dsimp only
    rw [conditional_weight μ T hf lab c hc bad]

#print axioms conditional_law
end ConditionalPowers.CellPower
