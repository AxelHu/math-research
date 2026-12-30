module
public import CommutingLifts.CumulantsBoxTrace

/-!
# Lifting scalar duals through the truncated trace pairing
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Coordinate.PowerBox
open Cochains MvPolynomial Finset
open scoped Classical

variable {K : Type*} [CommRing K] {s k i : ℕ} (N : ℕ)

variable {W : Type*} [AddCommGroup W] [Module K W] [Module (Pol K s) W]
    [IsScalarTower K (Pol K s) W]

/-- A polynomial lift of any scalar functional killed by the specified powers.
Values are unique modulo the ideal. -/
theorem trace_lift [Module.Projective (Pol K s) W] (f : W →ₗ[K] K)
    (h : ∀ j : Fin s, ∀ v : W, f ((X j ^ (N+1) : Pol K s) • v) = 0) :
    ∃ b : W →ₗ[Pol K s] Pol K s, ∀ v, (b v).coeff (corner N s) = f v := by
  choose p hp using trace_witness N f h
  let J := zone N K s s
  let g : W →ₗ[Pol K s] Pol K s ⧸ J :=
    { toFun := fun v => J.mkQ (p v)
      map_add' := fun x y => by
        rw [← map_add]
        apply (Submodule.Quotient.eq _).mpr
        refine (detects N _).mpr ?_
        intro a
        rw [mul_sub,mul_add,AddMonoidAlgebra.coeff_sub,_root_.sub_apply,
          AddMonoidAlgebra.coeff_add,_root_.add_apply,hp,hp,hp,smul_add,map_add,sub_self]
      map_smul' := fun a v => by
        rw [RingHom.id_apply,← map_smul]
        apply (Submodule.Quotient.eq _).mpr
        refine (detects N _).mpr ?_
        intro r
        rw [mul_sub,smul_eq_mul,← mul_assoc,AddMonoidAlgebra.coeff_sub,_root_.sub_apply,
          hp,hp,mul_smul,sub_self] }
  obtain ⟨b,hb⟩ := Module.projective_lifting_property J.mkQ g (Submodule.mkQ_surjective _)
  refine ⟨b,fun v => ?_⟩
  have he := extreme N (K := K) (s := s) (p := b v - p v)
    ((Submodule.Quotient.eq J).mp (LinearMap.congr_fun hb v))
  rw [AddMonoidAlgebra.coeff_sub,_root_.sub_apply,sub_eq_zero] at he
  have hv := hp v 1
  rw [one_mul,one_smul] at hv
  exact he.trans hv

theorem trace_zero {U : Type*} [AddCommGroup U] [Module (Pol K s) U]
    (b : U →ₗ[Pol K s] Pol K s) :
    (∀ v, (b v).coeff (corner N s) = 0) ↔ ∀ v, b v ∈ zone N K s s := by
  refine ⟨?_,fun h v => extreme N (h v)⟩
  intro h v
  exact (detects N _).mpr fun a => by simpa only [map_smul,smul_eq_mul] using h (a • v)

end Coordinate.PowerBox

end Cumulants

end
end CommutingLifts
