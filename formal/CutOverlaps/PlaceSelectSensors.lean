import CutOverlaps.PlaceSelectMount
import CutOverlaps.PlaceSelectChart

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {v : Place} {D : Finset Mat} {g : Prox v D}
namespace Prox.Mount

def pre (r : g.Mount) (i : Fin 2) : Mat := if i = 0 then 1 else r.U
def post (r : g.Mount) (j : Fin 2) : Mat := if j = 0 then 1 else r.T

def left (r : g.Mount) (i : Fin 2) : Mat := g.P⁻¹ * r.pre i
def right (r : g.Mount) (j : Fin 2) : Mat := r.post j * g.P

theorem pre_word (r : g.Mount) (i : Fin 2) : r.pre i ∈ words D := by
  unfold pre
  split
  · exact one_mem _
  exact Submonoid.subset_closure r.u

theorem post_word (r : g.Mount) (j : Fin 2) : r.post j ∈ words D := by
  unfold post
  split
  · exact one_mem _
  exact Submonoid.subset_closure r.t

def rows (r : g.Mount) : Mat := of fun i j => r.left i 0 j
def cols (r : g.Mount) : Mat := of fun i j => r.right j i 0

theorem read (r : g.Mount) (X : Mat) (i j : Fin 2) :
    (r.left i * X * r.right j) 0 0 = (r.rows * X * r.cols) i j := by
  simp only [mul_entry,rows,cols,of_apply]

theorem rows_ne (r : g.Mount) : r.rows.det ≠ 0 := by
  have e : (r.rows * g.P).det = g.coords r.U 0 1 := by
    have aux (i j) : (r.rows * g.P) i j = g.coords (r.pre i) 0 j := by
      simp only [mul_entry,rows,left,of_apply,coords]
    rw [det_fin_two,aux,aux,aux,aux]
    simp [pre,coords_one]
  have f := e.symm ▸ r.rowU
  rw [det_mul] at f
  exact (mul_ne_zero_iff.mp f).1

theorem cols_ne (r : g.Mount) : r.cols.det ≠ 0 := by
  have e : (g.P⁻¹ * r.cols).det = g.coords r.T 1 0 := by
    have aux (i j) : (g.P⁻¹ * r.cols) i j = g.coords (r.post j) i 0 := by
      rw [coords,mul_assoc]
      simp only [mul_entry,cols,right,of_apply]
    rw [det_fin_two,aux,aux,aux,aux]
    simp [post,coords_one]
  have f := e.symm ▸ r.colT
  rw [det_mul] at f
  exact (mul_ne_zero_iff.mp f).2

theorem combined (r : g.Mount) (i j : Fin 2) :
    r.left i * r.right j = g.coords (r.pre i * r.post j) := by
  simp only [left,right,coords,mul_assoc]

theorem top (r : g.Mount) (i j : Fin 2) :
    (r.left i * r.right j) 0 0 ≠ 0 := by
  rw [r.combined]
  fin_cases i <;> fin_cases j <;> simp [pre,post,coords_one,r.topU,r.topT,r.topUT]

end Prox.Mount

end CutOverlaps.PlaceSelect
