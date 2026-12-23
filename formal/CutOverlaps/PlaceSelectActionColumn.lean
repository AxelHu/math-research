import CutOverlaps.PlaceSelectActionPole

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

variable {U M T : Mat} {x y : ℂ} {j : Fin 2}

theorem column_set (u : U.det ≠ 0) (X : Mat) (j : Fin 2) :
    X.mulVec (U.col j) =
      ((U⁻¹*X*U) 0 j) • U.col 0 + ((U⁻¹*X*U) 1 j) • U.col 1 := by
  have e : X*U = U*(U⁻¹*X*U) := by rw [mul_assoc,coadj_assoc u]
  funext i
  change (X*U) i j = ((U⁻¹*X*U) 0 j)*U i 0 + ((U⁻¹*X*U) 1 j)*U i 1
  rw [e,mul_entry]
  ring

theorem col_nonzero (u : U.det ≠ 0) (j : Fin 2) : U.col j ≠ 0 := by
  intro bad
  have h : (U⁻¹ * U) j j = 0 := by
    change U⁻¹.mulVec (U.col j) j = 0
    rw [bad,mulVec_zero,Pi.zero_apply]
  rw [adj u, one_apply_eq] at h
  exact one_ne_zero h

namespace Pole

theorem primary (p : Pole M x) : M.mulVec (ray x) = p.a • ray x := by
  rw [← p.first,column_set p.u,p.diagonal]
  simp [diag2]

theorem secondary (p : Pole M x) : M.mulVec (p.U.col 1) = p.b • p.U.col 1 := by
  rw [column_set p.u,p.diagonal]
  simp [diag2]

theorem primary_nonzero (p : Pole M x) (one : M.det = 1)
    (s : Sends T x y) (unique : Sends M y y → y = x) :
    (p.U⁻¹ * T * p.U) 0 0 ≠ 0 := by
  intro z
  obtain ⟨c,nc,u⟩ := s
  have f := column_set p.u T 0
  rw [p.first,u,z,zero_smul,zero_add] at f
  have yb : M.mulVec (ray y) = p.b • ray y := by
    apply smul_right_injective _ nc
    dsimp only
    rw [← mulVec_smul,f,smul_comm c, f,mulVec_smul,p.secondary,smul_comm]
  have nz : p.b ≠ 0 :=
    (mul_ne_zero_iff.mp ((diag_det p.u p.diagonal).symm ▸ (show M.det ≠ 0 by rw [one]; simp))).2
  have eq := unique ⟨_,nz,yb⟩
  subst y
  have e := (smul_left_injective ℂ (ray_ne x)) (yb.symm.trans p.primary)
  exact p.strong.ne (congrArg norm e)

theorem lower_entry (p : Pole M x) (s : Sends T x y) (moved : y ≠ x) :
    (p.U⁻¹*T*p.U) 1 0 ≠ 0 := by
  intro z
  obtain ⟨c,nc,u⟩ := s
  have f := column_set p.u T 0
  rw [p.first,u,z,zero_smul,add_zero] at f
  apply moved
  apply ray_eq (a:=c⁻¹ * ((p.U⁻¹*T*p.U) 0 0))
  rw [← smul_smul,← f,inv_smul_smul₀ nc]

theorem secondary_moved (p : Pole M x) {G : Finset Mat} (ir : Irreducible G) :
    ∃ T ∈ G, (p.U⁻¹*T*p.U) 0 1 ≠ 0 := by
  by_contra! h
  apply ir
  refine ⟨p.U.col 1,col_nonzero p.u 1,fun T ht => ?_⟩
  exact ⟨_,by rw [column_set p.u,h T ht,zero_smul,zero_add]⟩

end Pole

end Projective

end CutOverlaps.PlaceSelect
