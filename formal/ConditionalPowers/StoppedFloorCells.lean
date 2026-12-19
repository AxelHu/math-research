import ConditionalPowers.StoppedActiveCells
import ConditionalPowers.TubeGridLabels
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
namespace ConditionalPowers.StoppedFloorCells
open LabelNetGeometry StoppedActiveCells StoppedCellWeights
abbrev V (k : ℕ) := EuclideanSpace ℝ (Fin k)

def tag {k : ℕ} (x : V k) := gridLabel (fun i=>x i)
def center {k : ℕ} (v : Fin k→ℤ) : V k := WithLp.toLp 2 (fun i=>(v i:ℝ))

theorem rounding {k : ℕ} (x : V k) : ‖x-center (tag x)‖ ≤ Real.sqrt k := by
  rw [←Real.sqrt_sq (norm_nonneg (x-center (tag x))),EuclideanSpace.real_norm_sq_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin k,(1:ℝ) := Finset.sum_le_sum fun i _=>by
      change (x i-(⌊x i⌋:ℝ))^2≤1
      have h1 := Int.floor_le (x i)
      have h2 := Int.lt_floor_add_one (x i)
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (le_of_lt (show x i-(⌊x i⌋:ℝ)<1 by linarith)))]
    _ = _ := by simp

variable {I : Type*} [Fintype I]
def labels {k : ℕ} (z : I→V k) : Finset (Fin k→ℤ) := by classical exact Finset.univ.image (fun i=>tag (z i))
def label {k : ℕ} (z : I→V k) (i : I) : labels z := by
  classical
  exact ⟨tag (z i),Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- The finite set is the actual range of the original floor map. All
positive surviving words of a cell have one and the same floor vector,
regardless of how small the cell's original mass was. -/
theorem cell_radius {k : ℕ} (z : I→V k) (h : I→ℝ) (j : labels z)
    (w : active (label z) h j) : ‖z w.val-center j.val‖≤Real.sqrt k := by
  have he := (mem.mp w.property).1
  have hr : tag (z w.val)=j.val := congrArg Subtype.val he
  rw [←hr]
  exact rounding _

#print axioms cell_radius
end ConditionalPowers.StoppedFloorCells
