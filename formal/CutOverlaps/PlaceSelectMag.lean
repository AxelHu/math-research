import CutOverlaps.PlaceSelectBasic

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

def mag (v : Place) (X : Mat) : ℝ :=
  max (max (v (X 0 0)) (v (X 0 1))) (max (v (X 1 0)) (v (X 1 1)))

variable {v : Place} {X Y : Mat} {C R : ℝ}

theorem mag_le : mag v X ≤ C ↔ ∀ i j, v (X i j) ≤ C := by
  simp only [mag,max_le_iff,Fin.forall_fin_two,and_assoc]

theorem val_le (v : Place) (X : Mat) (i j : Fin 2) : v (X i j) ≤ mag v X :=
  mag_le.mp le_rfl i j

theorem mag_nn (v : Place) (X : Mat) : 0 ≤ mag v X :=
  (v.nonneg _).trans (val_le v X 0 0)

theorem mag_eq (v : Place) (X : Mat) : ∃ i j, mag v X = v (X i j) := by
  unfold mag
  rcases max_choice (max (v (X 0 0)) (v (X 0 1))) (max (v (X 1 0)) (v (X 1 1))) with h|h <;> rw [h]
  · rcases max_choice (v (X 0 0)) (v (X 0 1)) with a|a
    · exact ⟨0,0,a⟩
    · exact ⟨0,1,a⟩
  rcases max_choice (v (X 1 0)) (v (X 1 1)) with a|a
  · exact ⟨1,0,a⟩
  · exact ⟨1,1,a⟩

theorem mag_lt (h : ∀ i j, v (X i j) < C) : mag v X < C := by
  obtain ⟨i,j,g⟩ := mag_eq v X
  exact g ▸ h i j

theorem mag_add (v : Place) (X Y : Mat) : mag v (X+Y) ≤ mag v X + mag v Y :=
  mag_le.mpr fun i j => (v.add_le _ _).trans (add_le_add (val_le v X i j) (val_le v Y i j))

theorem mag_sum (v : Place) (X Y : Mat) : mag v X ≤ mag v (X-Y) + mag v Y := by
  simpa only [sub_add_cancel] using mag_add v (X-Y) Y

theorem mag_mul (v : Place) (X Y : Mat) : mag v (X*Y) ≤ 2 * mag v X * mag v Y := by
  apply mag_le.mpr
  intro i j
  rw [mul_entry,mul_assoc,two_mul]
  refine (v.add_le _ _).trans (add_le_add ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_mul (val_le _ _ _ _) (val_le _ _ _ _) (v.nonneg _) (mag_nn _ _)

theorem mag_prod (x : mag v X ≤ C) (y : mag v Y ≤ R) : mag v (X*Y) ≤ 2*C*R :=
  (mag_mul _ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left x (by norm_num)) y (mag_nn _ _)
    (mul_nonneg (by norm_num) ((mag_nn _ _).trans x)))

theorem mag_one (v : Place) : mag v 1 = 1 := by simp [mag]

theorem Signed.inverse_size (u : Signed X) (v : Place) : mag v X⁻¹ = mag v X := by
  rw [inv_def,Ring.inverse_eq_inv,adjugate_fin_two]
  simp [mag,map_inv₀,u.abs v]
  ac_rfl

theorem mag_det (v : Place) (X : Mat) : v X.det ≤ 2 * mag v X * mag v X := by
  rw [det_fin_two,mul_assoc,two_mul]
  rw [sub_eq_add_neg]
  refine (v.add_le _ _).trans (add_le_add ?_ ?_) <;> simp only [map_mul,AbsoluteValue.map_neg] <;>
    exact mul_le_mul (val_le _ _ _ _) (val_le _ _ _ _) (v.nonneg _) (mag_nn _ _)

theorem Signed.lower (u : Signed X) (v : Place) : 1/2 ≤ mag v X := by
  have h := mag_det v X
  rw [u.abs v] at h
  nlinarith [mag_nn v X]

theorem mag_pos (u : X.det ≠ 0) (v : Place) : 0 < mag v X := by
  by_contra! bad
  have e := le_antisymm bad (mag_nn _ _)
  have h := (v.pos u).trans_le (mag_det v X)
  rw [e] at h
  simp at h

end CutOverlaps.PlaceSelect
