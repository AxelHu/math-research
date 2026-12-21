import CutOverlaps.AngleFlag
import CutOverlaps.FrameRead

/-! A flag is measurable as soon as each comparison of two
derivative cells is measurable. No choice of representatives
depending measurably on a tail is needed. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Components Cells Grid

variable {Γ Ω : Type*} [MeasurableSpace Γ] [MeasurableSpace Ω]
    {γ : Measure Γ} {β : ℝ} (s : Screen γ Ω β)

theorem Screen.measurable [Finite Γ] [MeasurableSingletonClass Γ]
    (m : ∀ g u, MeasurableSet {y | u ∈ (s.angle y).atPoint g}) :
    MeasurableSet s.mark := by
  classical
  have known (g : Γ) (U : Set Γ) :
      MeasurableSet {y | (s.angle y).atPoint g = U} := by
    have eq : {y | (s.angle y).atPoint g = U} =
        ⋂ u, {y | u ∈ (s.angle y).atPoint g ↔ u ∈ U} := by
      ext y
      simp only [mem_setOf_eq,mem_iInter,Set.ext_iff]
    rw [eq]
    apply MeasurableSet.iInter
    intro u
    by_cases h : u ∈ U
    · simpa only [h,iff_true] using m g u
    simp only [h,iff_false]
    exact (m g u).compl
  let allowed := {p : Γ × Set Γ |
    tolerance s.t * γ.real (s.label.atPoint p.1) < γ.real (s.label.atPoint p.1 ∩ p.2)}
  have eq : s.mark =
      ⋃ p ∈ allowed, {p.1} ×ˢ {y | (s.angle y).atPoint p.1 = p.2} := by
    ext ⟨g,y⟩
    constructor
    · intro h
      exact mem_iUnion₂.mpr ⟨(g,(s.angle y).atPoint g),h,rfl,rfl⟩
    intro h
    obtain ⟨⟨g',U⟩,yes,inG,inU⟩ := mem_iUnion₂.mp h
    change g = g' at inG
    change (s.angle y).atPoint g' = U at inU
    subst g'
    subst U
    exact yes
  rw [eq]
  exact MeasurableSet.biUnion allowed.to_countable fun p _ =>
    (measurableSet_singleton _).prod (known _ _)

variable {A : Type*} (T : Screen γ (Path A) β)

theorem Screen.later (future : ∀ x y : Path A,
    (∀ i, 0 ≤ i → x i = y i) → T.angle x = T.angle y) (g : Γ) :
    Grid.later 0 (rows T.mark g) := by
  intro x y agree
  have eq := future x y (by simpa using agree)
  simp only [rows,Screen.mark,mem_setOf_eq,eq]

end CutOverlaps.Angles
