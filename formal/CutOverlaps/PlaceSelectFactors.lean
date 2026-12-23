import CutOverlaps.PlaceSelectEigen

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {M : Mat} {x y : Vec} {a b : ℂ} {v : Place}

theorem large_basis (sum : a + b = M.trace) (prod : a * b = M.det)
    (ne : a ≠ b) : ∃ P : Mat, P.det ≠ 0 ∧ P⁻¹ * M * P = diag2 a b := by
  have t : a^2 - M.trace*a + M.det = 0 := by rw [← sum,← prod]; ring
  have u : b^2 - M.trace*b + M.det = 0 := by rw [← sum,← prod]; ring
  obtain ⟨x,nx,hx⟩ := eig_iff.mp t
  obtain ⟨y,ny,hy⟩ := eig_iff.mp u
  have p : (pair x y).det ≠ 0 := by
    intro bad
    obtain ⟨c,e⟩ := proportional nx bad
    have h : M.mulVec y = a • y := by
      rw [e, mulVec_smul,hx,smul_comm]
    exact ne ((smul_left_injective ℂ ny) (h.symm.trans hy))
  refine ⟨pair x y,p,?_⟩
  rw [mul_assoc, diagonalize hx hy, adj_assoc p]

theorem large_trace (u : Signed M) (t : 2 < v M.trace) :
    ∃ P : Mat, P.det ≠ 0 ∧ ∃ a b : ℂ, v b < v a ∧ P⁻¹ * M * P = diag2 a b := by
  obtain ⟨a,b,sum,prod⟩ := roots M
  have nd : a ≠ b ∧ v a ≠ v b := by
    have ne : v a ≠ v b := by
      intro eq
      have gt := t.trans_le (sum ▸ v.add_le a b)
      have h := u.abs v
      rw [← prod,map_mul,eq] at h
      linarith [sq_nonneg (v b - 1)]
    exact ⟨fun e => ne (congrArg v e),ne⟩
  rcases nd.2.lt_or_gt with h|h
  · obtain ⟨P,p,e⟩ := large_basis ((add_comm _ _).trans sum) ((mul_comm _ _).trans prod) nd.1.symm
    exact ⟨P,p,b,a,h,e⟩
  obtain ⟨P,p,e⟩ := large_basis sum prod nd.1
  exact ⟨P,p,a,b,h,e⟩

end CutOverlaps.PlaceSelect
