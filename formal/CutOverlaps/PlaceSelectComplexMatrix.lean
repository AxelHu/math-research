import CutOverlaps.PlaceSelectDiag
import CutOverlaps.PlaceSelectFrame

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

variable {X Y U V : Mat} {a b : ℂ}

def dual (f : Form) : Mat := of fun i j => f (single j i 1)

theorem as_trace (f : Form) (X : Mat) : f X = (dual f * X).trace := by
  have e (i j : Fin 2) : f (single i j (X i j)) = X i j * dual f j i := by
    have eq : single i j (X i j) = X i j • single i j (1:ℂ) := by
      rw [smul_single,smul_eq_mul,mul_one]
    rw [eq,map_smul,smul_eq_mul]
    rfl
  calc
    _ = f (∑ i, ∑ j, single i j (X i j)) := congrArg f (matrix_eq_sum_single X)
    _ = _ := by
      simp only [map_add,e,Fin.sum_univ_two,trace_fin_two,mul_entry]
      ring

theorem dual_ne {f : Form} (h : f ≠ 0) : dual f ≠ 0 := by
  intro e
  apply h
  ext M
  rw [as_trace,e,zero_mul,trace_zero,LinearMap.zero_apply]

theorem reg_pow (u : U.det ≠ 0) (n : ℕ) : (U^n).det ≠ 0 := by
  rw [det_pow]
  exact pow_ne_zero _ u

theorem regular {X : Mat} (u : X.det ≠ 0) : X ≠ 0 := by
  intro e
  exact u (by rw [e]; simp [det_fin_two])

theorem left_ne (u : U.det ≠ 0) (x : X ≠ 0) : U*X ≠ 0 := by
  intro e
  exact x (by rw [← adj_assoc u X,e,mul_zero])

theorem diag_inv (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (diag2 a b)⁻¹ = diag2 a⁻¹ b⁻¹ := by
  have p : (diag2 a b).det ≠ 0 := by simp [det_fin_two,diag2,ha,hb]
  have eq : diag2 a b * diag2 a⁻¹ b⁻¹ = 1 := by
    ext i j
    rw [diag_left]
    fin_cases i <;> fin_cases j <;> simp [diag2,ha,hb]
  rw [← adj_assoc p (diag2 a⁻¹ b⁻¹),eq,mul_one]

end Twist

end CutOverlaps.PlaceSelect
