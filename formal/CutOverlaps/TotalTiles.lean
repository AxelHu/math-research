import CutOverlaps.DerivativeGrid
import CutOverlaps.TileBounds

/-! Vector entries growing linearly with the length allow a
polynomial times the ambient number of derivative cells. -/

noncomputable section
namespace CutOverlaps.Angles
open Phase Components Grid

variable {Y K : Type*} [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype K] {L B : ℕ}

def globalCost (K : Type*) [Fintype K] (B : ℕ) := (2*(B:ℝ)+3)^Fintype.card K

theorem total_tiles {f : Y → K → ℝ} (bound : ∀ x i, |f x i| ≤ B*(L:ℝ)) (pos : 0 < L) :
    (grid L f).parts.card * tolerance (Fintype.card K*(L:ℝ)) ≤
      globalCost K B * (L:ℝ)^Fintype.card K := by
  have h : (1:ℝ) ≤ L := by exact_mod_cast pos
  have size := grid_size (L := L) (C := extent (B*(L:ℝ)) L) (f := f)
    (fun x i => (bound x i).trans (extent_mesh _ _))
  have cost := box_price K (C := B*(L:ℝ)) (t := L) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (tolerance_pos _).le).trans
    (cost.trans ?_)
  rw [globalCost,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) _

end CutOverlaps.Angles
