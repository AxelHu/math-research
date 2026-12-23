import CutOverlaps.PlaceSelectDiag
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {M : Mat} {x y : Vec} {a b : ℂ}

theorem vecEntry (M : Mat) (z : Vec) (i : Fin 2) :
    M.mulVec z i = M i 0 * z 0 + M i 1 * z 1 := by
  rw [mulVec,dotProduct,Fin.sum_univ_two]

theorem kill_iff : M.det = 0 ↔ ∃ z : Vec, z ≠ 0 ∧ M.mulVec z = 0 := by
  rw [← not_ne_iff, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro bad
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨z,w,e,n⟩ := bad
    exact ⟨z-w, sub_ne_zero.mpr n, by rw [mulVec_sub,e,sub_self]⟩
  rintro ⟨z,n,e⟩ inj
  exact n (inj (e.trans (mulVec_zero M).symm))

theorem eig_iff : a^2 - M.trace*a + M.det = 0 ↔
    ∃ z : Vec, z ≠ 0 ∧ M.mulVec z = a • z := by
  have eq : a^2 - M.trace*a + M.det = (M - a • (1:Mat)).det := by
    simp [det_fin_two, trace_fin_two]
    ring
  rw [eq,kill_iff]
  simp only [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero]

theorem roots (M : Mat) : ∃ a b : ℂ, a + b = M.trace ∧ a * b = M.det := by
  obtain ⟨d,e⟩ := IsAlgClosed.exists_pow_nat_eq (M.trace^2 - 4*M.det) (n:=2) (by decide)
  exact ⟨(M.trace+d)/2,(M.trace-d)/2, by ring, by linear_combination -e/4⟩

theorem root_cases (sum : a + b = M.trace) (prod : a * b = M.det)
    {z : Vec} (nz : z ≠ 0) {u : ℂ} (e : M.mulVec z = u • z) : u = a ∨ u = b := by
  have he := eig_iff.mpr ⟨z,nz,e⟩
  rw [← sum,← prod] at he
  have h : (u-a)*(u-b) = 0 := by linear_combination he
  simpa only [mul_eq_zero,sub_eq_zero] using h

def pair (x y : Vec) : Mat := of fun i j => if j = 0 then x i else y i

theorem diagonalize (hx : M.mulVec x = a • x) (hy : M.mulVec y = b • y) :
    M * pair x y = pair x y * diag2 a b := by
  ext i j
  rw [mul_entry,diag_right]
  have l := congrFun hx i
  have r := congrFun hy i
  rw [vecEntry,Pi.smul_apply,smul_eq_mul,mul_comm a] at l
  rw [vecEntry,Pi.smul_apply,smul_eq_mul,mul_comm b] at r
  fin_cases j <;> simp [pair,l,r]

theorem proportional (nx : x ≠ 0) (h : (pair x y).det = 0) : ∃ c : ℂ, y = c • x := by
  simp [det_fin_two,pair] at h
  by_cases a : x 0 = 0
  · have b : x 1 ≠ 0 := by
      intro b
      exact nx (by funext i; fin_cases i <;> simp [a,b])
    have k : y 0 = 0 := by
      simpa [a,b] using h
    exact ⟨y 1 / x 1,by funext i; fin_cases i <;> simp [a,k,b]⟩
  refine ⟨y 0 / x 0,?_⟩
  funext i
  fin_cases i
  · simp [a]
  change y 1 = (y 0 / x 0) * x 1
  field_simp
  linear_combination h

end CutOverlaps.PlaceSelect
