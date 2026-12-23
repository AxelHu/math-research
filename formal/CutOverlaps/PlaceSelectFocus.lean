import CutOverlaps.PlaceSelectCone

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {v : Place} {C : ℝ} {H : Mat} {z : Vec}

theorem Outside.le (h : Outside v C z) (hc : 1 ≤ C) (j : Fin 2) :
    v (z j) ≤ 4*C*v (z 0) := by
  fin_cases j
  · exact le_mul_of_one_le_left (v.nonneg _) (show 1 ≤ 4*C by linarith)
  exact h.2

theorem Focus.off (s : Focus v C H) (h : Outside v C z) (hc : 1 ≤ C)
    (i j : Fin 2) (off : i ≠ 0 ∨ j ≠ 0) :
    8*C*v (H i j * z j) ≤ v (H 0 0)*v (z 0) := by
  rw [map_mul]
  calc
    _ ≤ 8*C*(v (H i j)*(4*C*v (z 0))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.le hc j) (v.nonneg _)) (by linarith)
    _ = (32*C*C*v (H i j))*v (z 0) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (s.bound i j off) (v.nonneg _)

theorem Focus.image (s : Focus v C H) (h : Outside v C z) (hc : 1 ≤ C) :
    Inside v C (H.mulVec z) := by
  have sm := s.off h hc 0 1 (by simp)
  have lo := value_lower v (H 0 0 * z 0) (H 0 1 * z 1)
  rw [map_mul] at lo
  have z0 := v.nonneg (H 0 1 * z 1)
  have p := mul_pos s.top h.1
  have lower : v (H 0 0)*v (z 0) ≤ 2*v (H.mulVec z 0) := by
    rw [vecEntry]
    linarith [mul_le_mul_of_nonneg_right hc z0]
  refine ⟨by linarith,?_⟩
  rw [vecEntry H z 1]
  apply (mul_le_mul_of_nonneg_left (v.add_le _ _) (show 0 ≤ 2*C by linarith)).trans
  linarith [s.off h hc 1 0 (by simp),s.off h hc 1 1 (by simp)]

end CutOverlaps.PlaceSelect
