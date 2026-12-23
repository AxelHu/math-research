import CutOverlaps.PacketGainProbeForest

/-! A near-unit information estimate with a common good-event flag.
The continuation H can depend on the input. Its information about
the label is counted before testing and never charged twice. -/

noncomputable section
open MeasureTheory Set CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Decision

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P V O F : Cells Ω} {A D E : Set Ω} {β δ ε : ℝ}

open CutOverlaps.Components

variable {I M : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace M]
    {code : Ω → I} {x : I → M} {R : Set Ω}


variable {W H Y B : Cells Ω}

omit [IsFiniteMeasure μ] in
private theorem reveal [IsProbabilityMeasure μ]
    (s : Small β δ ε) (known : (F.pair W).refines V)
    (read : Y.refines H) (flag : B.parts.card ≤ 2) :
    (1-ε) * cmi μ V H F + cmi μ (W.pair H) (Y.pair B) (F.pair H) ≤
      cmi μ W Y F + 1 := by
  have past := cmi_weaken (Y := H) μ known
  have nn := mul_nonneg s.nonneg (cmi_nonneg μ V H F)
  have same : ((F.pair H).pair W).refines (W.pair H) :=
    (snd _ _).pair ((fst _ _).trans (snd _ _))
  have extended := cmi_weaken (Y := Y.pair B) μ same
  have all := cmi_chain μ W H (Y.pair B) F
  rw [Cells.pair_comm H,absorbed ((fst _ B).trans read)] at all
  have endBit := (cmi_le_entropy μ B W (F.pair Y)).trans (binary_bound μ B _ flag)
  rw [probReal_univ,cmi_symm μ B] at endBit
  linarith only [nn,past,extended,all,endBit,cmi_chain μ W Y B F]

omit [IsFiniteMeasure μ] in
theorem all_test [IsProbabilityMeasure μ]
    (s : Small β δ ε) (reported : W.refines F) (indexed : Indexing W code)
    (label : Determines F V code) (read : Y.refines H) (flag : B.parts.card ≤ 2)
    (mE : MeasurableSet E)
    (charts : Charts μ (W.pair H) V (Y.pair B) (F.pair H) E code M β δ) :
    (1-ε) * entropy μ univ V F ≤ cmi μ W Y F +
      (1 + Fintype.card I * overhead δ + μ.real E * bits (1/(Fintype.card I:ℝ))) := by
  have known : (F.pair W).refines V := fun z y h => label z y h.1 (indexed z y h.2)
  have report : (W.pair H).refines (F.pair H) :=
    ((fst _ _).trans reported).pair (snd _ _)
  have localLabel : Determines (F.pair H) V code :=
    fun z y h => label z y h.1
  have forest := charts.bound s report localLabel mE
  rw [probReal_univ,mul_one] at forest
  have outer := reveal (μ := μ) s known read flag
  rw [show cmi μ V H F = entropy μ univ V F - entropy μ univ V (F.pair H) from rfl] at outer
  linarith only [outer,forest]

def Observes (μ : Measure Ω) (W V Y F : Cells Ω) (code : Ω → I) (ε C : ℝ) : Prop :=
  ∃ β δ : ℝ, Small β δ ε ∧
    ∃ (H B : Cells Ω) (E : Set Ω), Y.refines H ∧ B.parts.card ≤ 2 ∧ MeasurableSet E ∧
      1 + Fintype.card I * overhead δ + μ.real E * bits (1/(Fintype.card I:ℝ)) ≤ C ∧
      Charts μ (W.pair H) V (Y.pair B) (F.pair H) E code ℝ β δ

omit [IsFiniteMeasure μ] in
theorem Observes.gain [IsProbabilityMeasure μ] {C : ℝ}
    (test : Observes μ W V Y F code ε C) (reported : W.refines F)
    (indexed : Indexing W code) (label : Determines F V code) :
    (1-ε) * entropy μ univ V F ≤ cmi μ W Y F + C := by
  obtain ⟨β,δ,s,H,B,E,read,flag,mE,bill,charts⟩ := test
  exact (all_test s reported indexed label read flag mE charts).trans
    (add_le_add le_rfl bill)

end DistinctPressure.PacketGain.Probe
