import CutOverlaps.DecisionTree

/-! Summing the decision estimate over all report cells and
removing the single common flag. The charge depends on the
success parameter, not the number or depth of the trees. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Decision
open Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V O R : Cells Ω} {β δ : ℝ}

theorem entropy_rows (μ : Measure Ω) [IsFiniteMeasure μ] (X R U : Cells Ω) :
    entropy μ univ X (R.pair U) = ∑ D ∈ R.parts, entropy μ D X U := by
  unfold entropy
  rw [R.integral_sum μ MeasurableSet.univ (score_integrable μ _ _ _)]
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [univ_inter]
  refine setIntegral_congr_fun (R.part_meas hD) fun x hx => ?_
  simp only [score,pointCost,pair,univ_inter,R.eq_of_mem hD hx,inter_assoc]

theorem entropy_base (μ : Measure Ω) [IsFiniteMeasure μ] (X R : Cells Ω) :
    entropy μ univ X R = ∑ D ∈ R.parts, entropy μ D X (blank Ω) := by
  rw [←entropy_rows,Cells.pair_comm R,pair_unit]

def Forest (μ : Measure Ω) (U V O R : Cells Ω) (β δ : ℝ) :=
  ∀ D ∈ R.parts, Tree μ U V O β δ D

theorem Forest.price [IsFiniteMeasure μ] (forest : Forest μ U V O R β δ)
    (hd : 0 < δ) (hb : 0 < β) (scale : 48 ≤ β*bits δ) :
    entropy μ univ V R ≤ 24/β * cmi μ U O R := by
  rw [cmi_symm,cmi,entropy_base μ V R,entropy_base μ O R,
    entropy_rows μ O R U,←Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum (fun D mem => (forest D mem).bound (R.part_meas mem) hd hb scale)

variable {W F H Y B : Cells Ω}

theorem remove_flag [IsProbabilityMeasure μ] (read : Y.refines H) (flag : B.parts.card ≤ 2) :
    cmi μ (W.pair H) (Y.pair B) (F.pair H) ≤ 1 + cmi μ W Y F := by
  have known : ((F.pair H).pair W).refines (W.pair H) :=
    (snd _ _).pair ((fst _ _).trans (snd _ _))
  refine (cmi_weaken μ known).trans ?_
  have h : (Y.pair B).refines H := (fst _ _).trans read
  have first := cmi_chain μ W H (Y.pair B) F
  rw [Cells.pair_comm H,absorbed h] at first
  have second := cmi_nonneg μ W H F
  have endBit := (cmi_le_entropy μ B W (F.pair Y)).trans (binary_bound μ B _ flag)
  rw [probReal_univ,cmi_symm μ B] at endBit
  linarith only [first,second,endBit,cmi_chain μ W Y B F]

theorem Forest.common [IsProbabilityMeasure μ]
    (forest : Forest μ (W.pair H) V (Y.pair B) (F.pair H) β δ)
    (hd : 0 < δ) (hb : 0 < β) (scale : 48 ≤ β*bits δ)
    (read : Y.refines H) (flag : B.parts.card ≤ 2) :
    entropy μ univ V (F.pair H) ≤ 24/β * (1 + cmi μ W Y F) :=
  (forest.price hd hb scale).trans
    (mul_le_mul_of_nonneg_left (remove_flag read flag) (by positivity))

end CutOverlaps.Decision
