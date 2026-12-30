module
public import CommutingLifts.BicumulantsAssembly

/-!
# Vanishing on moved allocations and factorization on stationary ones
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Fibres Frobenius

namespace Packed
variable {B G K : Type*} [Fintype B] [Fintype G] [Field K]
  (D : Packed B G) (r c : D.Table) (U : D.Inverses K)
  (a : Allocation D.tag) (j : Internal D.tag)

theorem moved (g : Perm B) (h : ¬∃ τ, shifted D.tag a τ = g) :
    D.diagonalEntry (D.fill r) (D.fill c) (D.dualTable U) g (a,j) = 0 := by
  rw [D.diagonal_formula]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro k _
  have hn : ((D.fill c (a,j)).act g⁻¹).whereTo ≠ (D.fill r (a,k)).whereTo :=
    fun h' => h (Fibres.fixed D.tag a h')
  rw [Board.top,ite_eq_right hn,Int.cast_zero,mul_zero]

theorem stationary (τ : Internal D.tag) :
    D.diagonalEntry (D.fill r) (D.fill c) (D.dualTable U) (shifted D.tag a τ) (a,j) =
      ∏ i, D.localDiagonal i r c U (τ i) (j i) := by
  rw [D.diagonal_formula]
  refine Eq.trans ?_ (inv_mul_cancel_left₀ (D.orientation_ne K a) _)
  congr 1
  unfold localDiagonal
  rw [Fintype.prod_sum (κ := D.Choices)
    (fun i k => U i (j i) k * (apolar (D.inside i) (r i k) (c i (j i) ∘ (τ i).symm) : K)),
    mul_sum]
  apply sum_congr rfl
  intro k _
  rw [fill,fill,D.act_assignment,D.same,Int.cast_mul,Int.cast_prod,
    prod_mul_distrib,mul_left_comm]
  rfl

theorem stationary_sum [CharZero K] (h : ∀ i, U i * D.atom K r c i = 1)
    (τ : Internal D.tag) :
    ∑ j : Internal D.tag, AddMonoidAlgebra.single (D.fill c (a,j)).wt
      (D.diagonalEntry (D.fill r) (D.fill c) (D.dualTable U) (shifted D.tag a τ) (a,j)) =
      ∏ i, (D.diagram i).gradedTrace K (τ i) := by
  simp_rw [D.stationary r c U a, D.diagram_trace _ r c U (h _)]
  rw [Fintype.prod_sum (κ := D.Choices) (fun i k =>
    AddMonoidAlgebra.single (∑ b, c i k b) (D.localDiagonal i r c U (τ i) k))]
  apply sum_congr rfl
  intro k _
  rw [AddMonoidAlgebra.prod_single,fill,assign_weight]

end Packed

end Bicumulants

end
end CommutingLifts
