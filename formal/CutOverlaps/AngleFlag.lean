import CutOverlaps.SectionMass

/-! For all proposals and scales there is one entropy flag.
The test inequalities are consequences of entropy and deterministic
inclusions, with the two conditional estimates integrated in opposite
orders. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Angles
open Cells Components

variable {Γ Ω : Type*} [MeasurableSpace Γ] [MeasurableSpace Ω]
    {γ : Measure Γ} {ν : Measure Ω} {β ε : ℝ} {E : Set (Γ × Ω)}

structure Screen (γ : Measure Γ) (Ω : Type*) (β : ℝ) where
  label : Cells Γ
  angle : Ω → Cells Γ
  t : ℝ
  cap : ℝ
  gap : t < cap
  count : ∀ y, (angle y).parts.card * tolerance cap ≤ 1
  information : ∀ y, cap + 1 - β * (cap-t) ≤ entropy γ univ (angle y) label

def Screen.mark (s : Screen γ Ω β) :=
  {z : Γ × Ω | z.1 ∈ heavy γ (s.angle z.2) s.label s.t}

def Covered (ν : Measure Ω) (E : Set (Γ × Ω)) (β : ℝ) : Prop :=
  ∀ g, ∃ (X Y : Cells Ω) (t : ℝ), 0 < t ∧ entropy ν univ X Y ≤ (1-2*β)*t ∧
    heavy ν X Y t ⊆ rows E g

def Screen.compatible (s : Screen γ Ω β) (E : Set (Γ × Ω)) (ε : ℝ) : Prop :=
  ∀ y, Listed (s.angle y) s.label (cols E y) s.t ε

variable [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]

theorem Screen.rare (s : Screen γ Ω β) (hβ : 0 ≤ β)
    (meas : MeasurableSet s.mark) : (γ.prod ν).real s.mark ≤ β := by
  refine col_upper meas hβ fun y => ?_
  change γ.real (heavy γ (s.angle y) s.label s.t) ≤ β
  exact few_flagged (μ := γ) (X := s.angle y) (Y := s.label)
    (s.count y) s.gap (s.information y)

theorem Screen.true_mass (s : Screen γ Ω β) (hβ : 0 ≤ β)
    (meas : MeasurableSet s.mark) (mE : MeasurableSet E) (cover : Covered ν E β) :
    β ≤ (γ.prod ν).real (E \ s.mark) := by
  have success : 2*β ≤ (γ.prod ν).real E := by
    refine row_lower mE fun g => ?_
    obtain ⟨X,Y,t,pos,sparse,sub⟩ := cover g
    exact (many_heavy pos sparse).trans (measureReal_mono sub)
  have union : E ⊆ (E \ s.mark) ∪ s.mark := by
    intro z hz
    by_cases h : z ∈ s.mark
    · exact Or.inr h
    exact Or.inl ⟨hz,h⟩
  have e := (measureReal_mono (μ := γ.prod ν) union).trans (measureReal_union_le _ _)
  linarith only [success,e,s.rare (ν := ν) hβ meas]

theorem Screen.false_mass (s : Screen γ Ω β) (nn : 0 ≤ ε)
    (meas : MeasurableSet s.mark) (mE : MeasurableSet E) (listed : s.compatible E ε) :
    (γ.prod ν).real (E \ s.mark) ≤ ε := by
  refine col_upper (mE.diff meas) nn fun y => ?_
  have m : MeasurableSet (cols E y) := (measurable_id.prodMk measurable_const) mE
  exact (listed y).small m

end CutOverlaps.Angles
