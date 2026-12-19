import MultiplicativeConvolutions.DisplacementLabelCounting
import MultiplicativeConvolutions.ClockMatrixObservations

/-! A bounded matrix perturbation maps a unit grid cell into a uniform
finite list of cells. The same row bound controls a transverse
projection of a path near a line it annihilates. -/
noncomputable section
namespace MultiplicativeConvolutions.ProjectionGridAmbiguity
open Set
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.CalendarGridList
open MultiplicativeConvolutions.DisplacementLabelCounting
open MultiplicativeConvolutions.ClockMatrixObservations
open scoped Classical BigOperators

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

omit [Fintype K] in
theorem matrixRead_limited_cell
    (T : K→J→ℝ) (H : ℕ) (hT : ∀ k,∑ j,|T k j|≤(H:ℝ))
    (y x : J→ℝ) (hD : ∀ j,|y j-x j|≤1) :
    ∀ k,|matrixRead T y k-matrixRead T x k|≤(H:ℝ) := by
  intro k
  unfold matrixRead
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _=>by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hD j) (abs_nonneg _)).trans_eq (mul_one _)).trans (hT k)

omit [Fintype K] in
theorem matrixRead_composition (T : K→J→ℝ) (P : J→I→ℝ) (u : I→ℝ) :
    matrixRead T (matrixRead P u)=matrixRead (fun k i=>∑ j,T k j*P j i) u := by
  funext k
  unfold matrixRead
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

omit [Fintype K] in
theorem matrixRead_scaled (T : K→J→ℝ) (x : J→ℝ) (r : ℝ) :
    matrixRead T (fun j=>r*x j)=(fun k=>r*matrixRead T x k) := by
  funext k
  unfold matrixRead
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _=>by ring

omit [Fintype K] in
theorem transverse_matrix_near_line (T : K→J→ℝ) (H : ℕ) (hT : ∀ k,∑ j,|T k j|≤(H:ℝ))
    (z : J→ℝ) (hz : matrixRead T z=0)
    (y x : J→ℝ) (r : ℝ) (hD : ∀ j,|y j-(x j+r*z j)|≤1) :
    ∀ k,|matrixRead T y k-matrixRead T x k|≤(H:ℝ) := by
  intro k
  have h := matrixRead_limited_cell T H hT y (fun j=>x j+r*z j) hD k
  rw [matrixRead_add_scaled,show matrixRead T z k=0 from congrFun hz k,mul_zero,add_zero] at h
  exact h

theorem projection_grid_list (T : K→J→ℝ) (a b H : ℕ)
    (hT : ∀ k,∑ j,|T k j|≤(H:ℝ)) :
    ∃ S : GridWord J a→Finset (GridWord K b),
      (∀ w,(S w).card≤(2*(H+1)+1)^(Fintype.card K)) ∧
      ∀ x : J→ℝ,(∀ j,-(a:ℝ)≤x j ∧ x j≤a) →
        floorWord b (matrixRead T x)∈S (floorWord a x) := by
  refine ⟨fun w=>(candidates (H+1) (gridIndex 1 (matrixRead T (fun j=>(w j).val)))).image
    (clipWord b),fun w=>Finset.card_image_le.trans_eq (candidates_card (H+1) _),?_⟩
  intro x hx
  let u (j : J) : ℝ := ((floorWord a x j).val:ℤ)
  have hNear (j : J) : |x j-u j|≤1 := by
    unfold u
    rw [clipped_grid_matches a x hx j]
    exact abs_le.mpr ⟨by linarith only [Int.floor_le (x j)],by linarith only [Int.lt_floor_add_one (x j)]⟩
  exact clipped_nearby_labels b H _ _ (matrixRead_limited_cell T H hT x u hNear)

end MultiplicativeConvolutions.ProjectionGridAmbiguity
