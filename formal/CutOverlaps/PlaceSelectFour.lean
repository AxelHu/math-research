import CutOverlaps.PlaceSelectSensors

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {v : Place} {D : Finset Mat} {g : Prox v D}
namespace Prox.Mount

def C (r : g.Mount) (i j : Fin 2) : ℝ :=
  max 1 (max (mag v (r.left i * r.right j) / v ((r.left i * r.right j) 0 0))
    (4*mag v (r.left i*r.rows⁻¹)*mag v (r.cols⁻¹*r.right j)))

theorem base (r : g.Mount) (i j : Fin 2) :
    Controlled v (r.C i j) (r.left i*r.right j) := by
  have pos := v.pos (r.top i j)
  exact ⟨le_max_left _ _,pos,(div_le_iff₀ pos).mp
    ((le_max_left _ _).trans (le_max_right _ _))⟩

theorem signed (r : g.Mount) (ok : ∀ Y ∈ D, Signed Y) (i j : Fin 2) :
    Signed (r.left i*r.right j) := by
  rw [r.combined]
  unfold Signed coords
  rw [coord_det g.p]
  exact Signed.word ok (mul_mem (r.pre_word i) (r.post_word j))

def chart (r : g.Mount) (ok : ∀ Y ∈ D, Signed Y) (ij : Fin 2 × Fin 2) : Chart v where
  L := r.left ij.1
  R := r.right ij.2
  C := r.C ij.1 ij.2
  l := nonsing (adj_ne g.p) (Signed.word ok (r.pre_word ij.1)).ne
  r := nonsing (Signed.word ok (r.post_word ij.2)).ne g.p
  sign := r.signed ok _ _
  axis := r.base _ _

theorem choose (r : g.Mount) (ok : ∀ Y ∈ D, Signed Y) (X : Mat) (sx : Signed X) :
    ∃ t, Controlled v (r.chart ok t).C ((r.chart ok t).reading X) := by
  obtain ⟨i,j,e⟩ := mag_eq v (r.rows*X*r.cols)
  rw [← r.read] at e
  have p := mag_pos (nonsing (nonsing r.rows_ne sx.ne) r.cols_ne) v
  refine ⟨(i,j),le_max_left _ _, e ▸ p, ?_⟩
  change mag v (r.left i * X * r.right j) ≤ r.C i j * v ((r.left i * X * r.right j) 0 0)
  rw [← e]
  have k := mag_mul v (r.left i*r.rows⁻¹) (r.rows*X*r.cols)
  have h := mag_prod k (le_refl (mag v (r.cols⁻¹*r.right j)))
  have eq : r.left i*r.rows⁻¹ * (r.rows*X*r.cols) * (r.cols⁻¹*r.right j) =
      r.left i * X * r.right j := by simp only [mul_assoc,coadj_assoc r.cols_ne,adj_assoc r.rows_ne]
  rw [eq] at h
  refine h.trans ?_
  have t : 4*mag v (r.left i*r.rows⁻¹)*mag v (r.cols⁻¹*r.right j) ≤ r.C i j :=
    (le_max_right _ _).trans (le_max_right _ _)
  have u := mul_le_mul_of_nonneg_right t (mag_nn v (r.rows*X*r.cols))
  linarith

end Prox.Mount

end CutOverlaps.PlaceSelect
