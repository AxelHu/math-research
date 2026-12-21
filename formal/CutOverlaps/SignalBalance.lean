import CutOverlaps.SignalApplications

/-! One-sided information comparison at a cut. The spelling
is X, the next block is J and the starting point is read
as Z. The report R knows an approximation V of the point.
R and Z together recover the tail reading U up to a list. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Signal
open Cells

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X R Z V : Cells Ω}

theorem balance (h : X.refines R) (J Z : Cells Ω) :
    cmi μ X (J.pair Z) R =
      cmi μ Z (X.pair J) (blank Ω) - cmi μ Z R (blank Ω) +
      entropy μ univ J (R.pair Z) - entropy μ univ J X := by
  have main := cmi_chain μ Z (R.pair J) X (blank Ω)
  rw [pair_unit,regroup,Cells.pair_comm R X,absorbed h,cmi_chain μ Z R J,pair_unit,
    cmi_symm μ Z J,cmi_symm μ Z X] at main
  have simple : cmi μ X J R - cmi μ J Z R =
      entropy μ univ J (R.pair Z) - entropy μ univ J X := by
    rw [cmi_symm μ X J,cmi,cmi,Cells.pair_comm R X,absorbed h]
    ring
  rw [cmi_chain]
  linarith only [main,simple]

theorem observation_bound (h : X.refines R) (fine : Z.refines V) (J U : Cells Ω) :
    cmi μ X (J.pair Z) R ≤
      cmi μ Z (X.pair J) (blank Ω) + cmi μ J X (blank Ω) -
      entropy μ univ V (blank Ω) + entropy μ univ V R -
      cmi μ J U (blank Ω) + entropy μ univ U (R.pair Z) := by
  have coarse := cmi_weaken μ (Y := R) (R := blank Ω)
    (((blank Ω).snd Z).trans fine)
  unfold cmi at coarse
  rw [pair_unit] at coarse
  have cost := observe_cost μ J R Z U
  have drop := entropy_mono μ MeasurableSet.univ J (R.snd U)
  rw [Signal.balance μ h]
  simp only [cmi,pair_unit]
  linarith only [coarse,cost,drop]

end CutOverlaps.Signal
