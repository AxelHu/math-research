import SliceOscillations.Strips.Rows

/-! The all-direction multiplier at the first step cannot be decreased. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Sharp

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def column (j : Fin 13) : Word 1 := fun _ => (GaussianPins.pair 6).symm (0,j)

theorem injective : Injective column := by
  intro i j e
  have h := congrArg (fun w : Word 1 => GaussianPins.pair 6 (w 0)) e
  simpa only [column,Equiv.apply_symm_apply,Prod.mk.injEq,true_and] using h

def point (j : Fin 13) := tiny.wordMap 1 (column j) zeroPoint

theorem fixed (j : Fin 13) : project 1 (point j) = project 1 (point 0) := by
  rw [point,point,System.wordMap,System.wordMap,System.wordMap,System.wordMap,
    System.step,System.step,← sub_eq_zero,← difference,add_sub_add_right_eq_sub]
  change ((↑(1:Circle):ℂ) * (grid 6 (column j 0)-grid 6 (column 0 0))).re = 0
  simp [column,grid]

theorem attained : ∃ y : ℝ, count 1 y univ 1 = 13 := by
  let y := project 1 (point 0)
  refine ⟨y,le_antisymm (Rows.cap _ _) ?_⟩
  rw [← Fintype.card_fin 13,← Finset.card_univ]
  refine Finset.card_le_card_of_injOn column ?_ injective.injOn
  intro j _
  exact (hit_iff (w := column j)).mpr ⟨point j,⟨zeroPoint,⟨fun _ => 0,rfl⟩,rfl⟩,fixed j⟩

end SliceOscillations.Strips.Sharp
