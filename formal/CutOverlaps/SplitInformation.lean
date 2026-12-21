import CutOverlaps.SplitPredictor

/-! Binary tests control the entropy of the decision at a node.
One common finite observation serves all nodes. Each test event
is a function of that observation, with the node fixed. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Decision
open Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A D : Set Ω} {O : Cells Ω} {β δ : ℝ}

structure Test (μ : Measure Ω) (O : Cells Ω) (β δ : ℝ) (D A : Set Ω) where
  E : Set Ω
  measurable : MeasurableSet E
  read : O.refines (flag E measurable)
  small : 2 * μ.real (D ∩ A) ≤ μ.real D
  pos : 0 < μ.real (D ∩ A)
  floor : δ * μ.real D ≤ μ.real (D ∩ A)
  good : β/2 * μ.real (D ∩ A) ≤ μ.real ((D ∩ E) ∩ A)
  bad : μ.real ((D ∩ E) ∩ Aᶜ) ≤ δ * μ.real (D ∩ Aᶜ)

variable [IsFiniteMeasure μ]

theorem Test.decision (t : Test μ O β δ D A) (mD : MeasurableSet D)
    (mA : MeasurableSet A) (hd : 0 < δ) (hb : 0 < β) (scale : 48 ≤ β*bits δ) :
    entropy μ D (flag A mA) (blank Ω) ≤
      24/β * (entropy μ D O (blank Ω) - entropy μ D O (flag A mA)) := by
  have e := balance μ D (flag A mA) (blank Ω) O
  rw [pair_unit,pair_unit] at e
  have imp := saving μ mD mA t.measurable t.read
  have h := split_gain t.pos t.small measureReal_nonneg (cut_mass μ mD mA)
    hd t.floor hb scale t.good t.bad imp
  have eq : entropy μ D (flag A mA) (blank Ω) - entropy μ D (flag A mA) O =
      entropy μ D O (blank Ω) - entropy μ D O (flag A mA) := by linarith only [e]
  rw [eq] at h
  exact (flag_row μ mD mA D).trans_le h

end CutOverlaps.Decision
