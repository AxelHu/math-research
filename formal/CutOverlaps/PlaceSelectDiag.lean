import CutOverlaps.PlaceSelectBasic

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {P A : Mat} {a b : ℂ}

abbrev diag2 (a b : ℂ) : Mat := !![a,0;0,b]

theorem diag_left (M : Mat) (i j : Fin 2) :
    (diag2 a b * M) i j = (if i = 0 then a else b) * M i j := by
  fin_cases i <;> simp [mul_entry, diag2]

theorem diag_right (M : Mat) (i j : Fin 2) :
    (M * diag2 a b) i j = M i j * (if j = 0 then a else b) := by
  fin_cases j <;> simp [mul_entry, diag2]

theorem diag_pow (a b : ℂ) (n : ℕ) : diag2 a b ^ n = diag2 (a^n) (b^n) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag2]
  | succ n ih =>
    rw [pow_succ,ih]
    ext i j
    rw [diag_left]
    fin_cases i <;> fin_cases j <;> simp [diag2,pow_succ]

theorem diag_exponents (hp : P.det ≠ 0) (hd : P⁻¹ * A * P = diag2 a b) (m : ℕ) :
    P⁻¹ * A^m * P = diag2 (a^m) (b^m) := by
  rw [← diag_pow, ← hd]
  induction m with
  | zero => rw [pow_zero,pow_zero,mul_one,adj hp]
  | succ m ih => rw [pow_succ,pow_succ,← ih]; simp only [mul_assoc, coadj_assoc hp]

theorem coord_det (hp : P.det ≠ 0) (A : Mat) : (P⁻¹ * A * P).det = A.det := by
  rw [det_mul,det_mul,mul_comm _ P.det,← mul_assoc,← det_mul,coadj hp,det_one,one_mul]

theorem diag_det (hp : P.det ≠ 0) (hd : P⁻¹ * A * P = diag2 a b) : a * b = A.det := by
  rw [← coord_det hp A,hd]
  simp [diag2,det_fin_two]

theorem diag_sum (a b : ℂ) :
    diag2 a b = a • single 0 0 1 + b • single 1 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2]

theorem cut_entry (B : Mat) (i j : Fin 2) :
    single i i 1 * B * single j j 1 = single i j (B i j) := by
  ext k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp

end CutOverlaps.PlaceSelect
