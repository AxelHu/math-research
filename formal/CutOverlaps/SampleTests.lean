import CutOverlaps.SampleAtoms

/-! An arbitrary common test observation may include the translate.
The comparison is made for each retained word and continuation,
without mentioning a conditional probability on a null atom. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid.Selection

variable {A ι S : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace S]
    {p : Process A} {ν : ι → Measure (Future A)} [∀ i, IsProbabilityMeasure (ν i)]
    {ε η β δ : ℝ} {b N : ℕ} {e : Ends p ν ε η} {j : ι}
    (a : Selection e j b N β) (σ : Measure S) [IsProbabilityMeasure σ]
    {x : Path A} {E : Set (Path A × S)}

theorem survives (hx : x ∈ a.T) :
    (1-β/2) * ((experiment p b (ν j)).prod σ).real (Prod.fst ⁻¹' a.WH.atPoint x) ≤
      ((experiment p b (ν j)).prod σ).real
        ((Prod.fst ⁻¹' a.T) ∩ (Prod.fst ⁻¹' a.WH.atPoint x)) := by
  rw [←preimage_inter,marginal,marginal]
  exact a.regularity.pair hx

theorem correct (hx : x ∈ a.T)
    (good : β * ((experiment p b (ν j)).prod σ).real (Prod.fst ⁻¹' a.WH.atPoint x) ≤
      ((experiment p b (ν j)).prod σ).real (E ∩ (Prod.fst ⁻¹' a.WH.atPoint x))) :
    β/2 * (a.sample.prod σ).real (Prod.fst ⁻¹' a.WH.atPoint x) ≤
      (a.sample.prod σ).real (E ∩ (Prod.fst ⁻¹' a.WH.atPoint x)) := by
  rw [sample,cond_product σ a.measurable]
  exact true_test (measurable_fst a.measurable) (measurable_fst (a.WH.meas x))
    a.pos.le (a.survives σ hx) good

theorem incorrect (hx : x ∈ a.T) (nonneg : 0 ≤ δ)
    (bad : ((experiment p b (ν j)).prod σ).real (E ∩ (Prod.fst ⁻¹' a.WH.atPoint x)) ≤
      δ * ((experiment p b (ν j)).prod σ).real (Prod.fst ⁻¹' a.WH.atPoint x)) :
    (a.sample.prod σ).real (E ∩ (Prod.fst ⁻¹' a.WH.atPoint x)) ≤
      (2*δ) * (a.sample.prod σ).real (Prod.fst ⁻¹' a.WH.atPoint x) := by
  rw [sample,cond_product σ a.measurable]
  exact false_test (measurable_fst a.measurable) a.cap nonneg (a.survives σ hx) bad

theorem supported : ∀ᵐ z ∂a.sample.prod σ, z.1 ∈ a.T := by
  rw [ae_iff]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [sample,cond_product σ a.measurable,conditional_real _ (measurable_fst a.measurable)]
  have eq : (Prod.fst ⁻¹' a.T) ∩ {z : Path A × S | z.1 ∉ a.T} = ∅ :=
    inter_compl_self _
  rw [eq,measureReal_empty,zero_div]

end CutOverlaps.Grid.Selection
