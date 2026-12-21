import CircleLists.Ordered.RateEnergy

/-! Finite-dimensional Parseval on exactly the span of the vectors used in a test. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Hilbert

variable {U V X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem parseval {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ U) (x : U) :
    ∑ j, ‖⟪x,b j⟫_ℂ‖^2 = ‖x‖^2 := by
  have h := congrArg Complex.re (b.sum_inner_mul_inner x x)
  rw [Complex.re_sum,re_diag] at h
  apply Eq.trans _ h
  refine sum_congr rfl (fun j _ => ?_)
  rw [←inner_conj_symm (b j) x,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

theorem reduce_span {n : ℕ} (y : Fin n → U) :
    ∃ (m : ℕ) (b : Fin m → U), Orthonormal ℂ b ∧
      ∀ j, ‖y j‖^2 = ∑ i, ‖⟪y j,b i⟫_ℂ‖^2 := by
  let E := Submodule.span ℂ (Set.range y)
  letI : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
  let b := stdOrthonormalBasis ℂ E
  refine ⟨_,E.subtypeₗᵢ ∘ b,b.orthonormal.comp_linearIsometry E.subtypeₗᵢ,?_⟩
  intro j
  let z : E := ⟨y j,Submodule.subset_span (Set.mem_range_self j)⟩
  exact (parseval b z).symm

def HS (T : U →L[ℂ] V) (M : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → U), Orthonormal ℂ v → ∑ i, ‖T (v i)‖^2 ≤ M

theorem HS.star_le [CompleteSpace U] [CompleteSpace V] {T : U →L[ℂ] V} {M : ℝ}
    (h : HS T M) : HS (adjoint T) M := by
  intro n v hv
  obtain ⟨m,b,hb,he⟩ := reduce_span (fun j => adjoint T (v j))
  simp_rw [he]
  rw [sum_comm]
  apply le_trans _ (h m b hb)
  apply sum_le_sum
  intro j _
  simp only [adjoint_inner_left]
  exact hv.sum_inner_products_le _

end Hilbert

end CircleLists.Ordered
