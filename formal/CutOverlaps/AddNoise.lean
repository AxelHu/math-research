import CutOverlaps.TrimComparison
import CutOverlaps.CellProjection
import CutOverlaps.IndependentPieces

/-! Appending an independent probability space preserves domination,
conditional sampling on the first coordinate, and independence from
a first-coordinate reading when each section is independent of it. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Grid

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ ν : Measure Ω} (σ : Measure S) [IsProbabilityMeasure σ]
    {D : ℝ} {T : Set Ω}

theorem fst_law (μ : Measure Ω) : MeasurePreserving Prod.fst (μ.prod σ) μ :=
  ⟨measurable_fst,Measure.fst_prod⟩

omit [MeasurableSpace Ω] [MeasurableSpace S] in
theorem fst_preimage (T : Set Ω) :
    (Prod.fst : Ω × S → Ω) ⁻¹' T = T ×ˢ univ := by
  ext x
  simp

theorem marginal (μ : Measure Ω) (U : Set Ω) :
    (μ.prod σ).real (Prod.fst ⁻¹' U) = μ.real U := by
  rw [fst_preimage,measureReal_prod_prod,probReal_univ,mul_one]

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem dominated_product (hD : 0 ≤ D) (h : Cells.Dominates μ ν D) :
    Cells.Dominates (μ.prod σ) (ν.prod σ) D := by
  intro E mE
  have a : (ν.prod σ) E ≤ ENNReal.ofReal D * (μ.prod σ) E := by
    rw [Measure.prod_apply_symm mE,Measure.prod_apply_symm mE,
      ←lintegral_const_mul _ (measurable_measure_prodMk_right mE)]
    refine lintegral_mono fun s => ?_
    have b := ENNReal.ofReal_le_ofReal
      (h _ ((measurable_id.prodMk (show Measurable (fun _ : Ω => s) from measurable_const)) mE))
    rw [ENNReal.ofReal_mul hD,measureReal_def,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at b
    exact b
  have le := ENNReal.toReal_mono (by finiteness) a
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hD] at le
  exact le

theorem cond_product (mT : MeasurableSet T) :
    (ProbabilityTheory.cond μ T).prod σ =
      ProbabilityTheory.cond (μ.prod σ) (Prod.fst ⁻¹' T) := by
  ext E mE
  have hT : MeasurableSet ((Prod.fst : Ω × S → Ω) ⁻¹' T) := measurable_fst mT
  have same : (μ.prod σ) (Prod.fst ⁻¹' T) = μ T := by
    rw [fst_preimage,Measure.prod_prod,measure_univ,mul_one]
  rw [ProbabilityTheory.cond_apply hT,same,Measure.prod_apply_symm mE,
    Measure.prod_apply_symm (hT.inter mE),
    ←lintegral_const_mul _ (measurable_measure_prodMk_right (hT.inter mE))]
  refine lintegral_congr fun s => ?_
  rw [ProbabilityTheory.cond_apply mT]
  rfl

theorem separate_product {P : Cells Ω} {R : Cells (Ω × S)}
    (h : ∀ z : Ω × S, ∀ s : S,
      μ (((fun x => (x,s)) ⁻¹' R.atPoint z) ∩ P.atPoint z.1) =
        μ ((fun x => (x,s)) ⁻¹' R.atPoint z) * μ (P.atPoint z.1)) :
    Cells.Separate (μ.prod σ) (P.read measurable_fst) R := by
  intro z
  have eq : (μ.prod σ) (R.atPoint z ∩ (P.read measurable_fst).atPoint z) =
      (μ.prod σ) (R.atPoint z) * μ (P.atPoint z.1) := by
    rw [Measure.prod_apply_symm ((R.meas z).inter ((P.read measurable_fst).meas z)),
      Measure.prod_apply_symm (R.meas z),
      ←lintegral_mul_const _ (measurable_measure_prodMk_right (R.meas z))]
    exact lintegral_congr (h z)
  change _ = _ * (μ.prod σ).real (Prod.fst ⁻¹' P.atPoint z.1)
  rw [marginal,measureReal_def,eq,ENNReal.toReal_mul]
  rfl

end CutOverlaps.Grid
