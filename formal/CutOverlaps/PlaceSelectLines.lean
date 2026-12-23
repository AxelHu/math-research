import CutOverlaps.PlaceSelectEigen
import CutOverlaps.PlaceSelectFrame

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {M X Y : Mat} {x y : Vec} {a : ℂ} {D : Finset Mat}

theorem one_line (ns : ∀ c : ℂ, M ≠ c • (1:Mat)) (nx : x ≠ 0)
    (hx : M.mulVec x = a • x) (hy : M.mulVec y = a • y) : ∃ c : ℂ, y = c • x := by
  refine proportional nx ?_
  by_contra p
  apply ns a
  have dd : diag2 a a = a • (1:Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag2]
  have eq := congrArg (fun U => U * (pair x y)⁻¹) (diagonalize hx hy)
  simpa only [dd, mul_assoc, coadj p, mul_one, smul_mul_assoc, mul_smul_comm, one_mul] using eq

/-- This linear functional detects whether the prospective left
factor sends a specified line into itself. -/
def cross (x : Vec) : Form where
  toFun L := x 0 * L.mulVec x 1 - x 1 * L.mulVec x 0
  map_add' L K := by simp only [add_mulVec,Pi.add_apply]; ring
  map_smul' c L := by simp only [smul_mulVec,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem cross_ne (nx : x ≠ 0) : cross x ≠ 0 := by
  intro e
  have a := LinearMap.congr_fun e (single 1 0 1)
  have b := LinearMap.congr_fun e (single 0 1 1)
  simp [cross,single_mulVec] at a b
  exact nx (by funext i; fin_cases i <;> simp [a,b])

theorem cross_zero (hx : M.mulVec x = a • x) : cross x M = 0 := by
  simp [cross,hx]
  ring

theorem tested_line (ns : ∀ c : ℂ, M ≠ c • (1:Mat)) (u : X.det ≠ 0)
    (a : ℂ) : ∃ f : Form, f ≠ 0 ∧ ∀ h : Mat, f h ≠ 0 →
      ∀ y : Vec, y ≠ 0 → M.mulVec y = a • y →
      ∀ c : ℂ, (X * h).mulVec y = c • y → False := by
  by_cases h : ∃ z : Vec, z ≠ 0 ∧ M.mulVec z = a • z
  · obtain ⟨x,nx,hx⟩ := h
    refine ⟨(cross x).comp (sandwich X 1),sandwich_ne u (by simp) (cross_ne nx),?_⟩
    intro H f y ny hy c eq
    obtain ⟨s,rfl⟩ := one_line ns ny hy hx
    apply f
    change cross (s • y) (X * H * 1) = 0
    rw [mul_one]
    apply cross_zero (a:=c)
    rw [mulVec_smul,eq,smul_comm]
  exact ⟨_,entry_ne 0 0,fun _ _ y ny hy => (h ⟨y,ny,hy⟩).elim⟩

end CutOverlaps.PlaceSelect
