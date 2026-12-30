module
public import CommutingLifts.BicumulantsNormalize

/-!
# Trace through complementary apolar monomials, including empty weight spaces
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix
namespace Frobenius
variable {I K V : Type*} [Fintype I] [Field K]
  [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem trace_by_duals (v : I → V) (p : I → V →ₗ[K] K)
    (h : ∀ i j, p i (v j) = if i = j then 1 else 0)
    (hc : Fintype.card I = finrank K V) (f : V →ₗ[K] V) :
    LinearMap.trace K V f = ∑ i, p i (f (v i)) := by
  have hi : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro x hx i
    have he := congrArg (p i) hx
    simpa [map_sum,h] using he
  let b := Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' hc).ge
  have hb (j : I) : b j = v j := Basis.mk_apply _ _ _
  have hp (i : I) : p i = b.coord i := by
    apply b.ext
    intro j
    rw [Basis.coord_apply,Basis.repr_self,hb,h,Finsupp.single_apply,eq_comm]
  rw [LinearMap.trace_eq_matrix_trace K b,Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,hp,Basis.coord_apply,hb]

end Frobenius

namespace Packed
variable {B G K I : Type*} [Fintype B] [Field K] (D : Packed B G) (d : Bi)

def evaluate (u : Word B G) : D.space d K →ₗ[K] K where
  toFun x := if hu : u.wt = D.bidegree - d then x.val ⟨u,hu⟩ else 0
  map_add' := by intro x y; split <;> simp
  map_smul' := by intro a x; split <;> simp

theorem evaluate_generator (u : Word B G) (v : Word.Piece B G d) :
    D.evaluate d u (D.generator d (K := K) v) = (D.blank.top u v.val : K) := by
  by_cases hu : u.wt = D.bidegree - d
  · simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left hu]
    rfl
  · have ht : u.wt + v.val.wt ≠ D.bidegree := by
      intro he
      apply hu
      rw [← he,v.property]
      ext <;> simp
    rw [D.dual _ _ ht]
    simp [evaluate,hu]

variable [Fintype I] (u v : I → Word B G) (P : Matrix I I K)

def functional (j : I) : D.space d K →ₗ[K] K :=
  ∑ i, P j i • D.evaluate d (u i)

theorem test (j : I) (w : Word.Piece B G d) :
    D.functional d u P j (D.generator d w) =
      ∑ i, P j i * (D.blank.top (u i) w.val : K) := by
  simp only [functional,LinearMap.sum_apply,LinearMap.smul_apply,evaluate_generator,
    smul_eq_mul]

end Packed

end Bicumulants

end
end CommutingLifts
