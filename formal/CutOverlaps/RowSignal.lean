import CutOverlaps.PlaneIntrinsic

/-! Relative information in one spelling row. The test may
depend on the proposed spelling, but its outcome for that
proposal must be readable from the common observation. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Signal
open Cells

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X O R F : Cells Ω} {U V : Set Ω}

def row (X O R : Cells Ω) (U : Set Ω) :=
  (∫ x in U, score μ univ O R x ∂μ) - ∫ x in U, score μ univ O X x ∂μ

theorem total (h : X.refines R) (O : Cells Ω) :
    cmi μ O X R = ∑ U ∈ X.parts, row μ X O R U := by
  rw [cmi,Cells.pair_comm R X,absorbed h,entropy,entropy,
    X.integral_sum μ MeasurableSet.univ (score_integrable _ _ _ _),
    X.integral_sum μ MeasurableSet.univ (score_integrable _ _ _ _),
    ←Finset.sum_sub_distrib]
  simp only [row,univ_inter]

omit [IsFiniteMeasure μ] in
theorem read_row (h : U ∈ X.parts) (B : Set Ω) (sub : B ⊆ U)
    (meas : MeasurableSet B) (O : Cells Ω) :
    (∫ x in B, score μ univ O X x ∂μ) =
      ∫ x in B, score μ U O (blank Ω) x ∂μ := by
  refine setIntegral_congr_fun meas fun x hx => ?_
  simp only [score,pointCost,pair,X.eq_of_mem h (sub hx),blank_at,univ_inter,inter_univ]

theorem row_nonneg (h : X.refines R) (O : Cells Ω) (U : Set Ω) (mem : U ∈ X.parts) :
    0 ≤ row μ X O R U := by
  obtain ⟨x,rfl⟩ := X.represented mem
  have here : R.atPoint x ∈ R.parts := R.finite.mem_toFinset.mpr (mem_range_self x)
  rw [row,sub_nonneg,read_row μ mem _ Subset.rfl (X.meas x),read_row μ here _ (h x) (X.meas x)]
  exact predict μ (X.meas x) (R.meas x) (h x) O
    (show (blank Ω).refines (blank Ω) from fun _ => Subset.rfl)

theorem split (h : O.refines F) (mU : MeasurableSet U) (V : Set Ω) :
    (∫ x in U, score μ V O (blank Ω) x ∂μ) =
      (∫ x in U, score μ V F (blank Ω) x ∂μ) +
      ∫ x in U, score μ V O F x ∂μ := by
  rw [←integral_add (score_integrable _ _ _ _).integrableOn
    (score_integrable _ _ _ _).integrableOn]
  refine setIntegral_congr_fun mU fun x _ => ?_
  have eq : F.pair O = O := (Cells.pair_comm F O).trans (absorbed h)
  simp only [score,pair_unit,eq]
  ring

theorem gain (h : X.refines R) (read : O.refines F) (x : Ω) :
    (∫ y in X.atPoint x, score μ (R.atPoint x) F (blank Ω) y ∂μ) -
      entropy μ (X.atPoint x) F (blank Ω) ≤ row μ X O R (X.atPoint x) := by
  have m := X.meas x
  have hx : X.atPoint x ∈ X.parts := X.finite.mem_toFinset.mpr (mem_range_self x)
  have hr : R.atPoint x ∈ R.parts := R.finite.mem_toFinset.mpr (mem_range_self x)
  rw [row,read_row μ hr _ (h x) m,read_row μ hx _ Subset.rfl m,
    split μ read m,split μ read m]
  have pred := predict μ m (R.meas x) (h x) O (show F.refines F from fun _ => Subset.rfl)
  unfold entropy at *
  linarith only [pred]

end CutOverlaps.Signal
