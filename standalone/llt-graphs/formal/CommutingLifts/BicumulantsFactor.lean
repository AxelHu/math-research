module
public import CommutingLifts.BicumulantsDiagonal

/-!
# Induction of the apolar modules and multiplication of their Frobenius polynomials
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Fibres Frobenius
namespace Packed

variable {B G K : Type*} [Fintype B] [Fintype G] [Field K] [CharZero K] (D : Packed B G)

theorem induced_trace (hf : ∀ i, HasFactorial K (D.inside i)) : D.IsInduced K := by
  unfold HasFactorial at hf
  choose r c hrc using hf
  let U : D.Inverses K := fun i => (D.atom K r c i)⁻¹
  have h (i) : U i * D.atom K r c i = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (same_det (hrc i)))
  intro g
  rw [D.trace_full r c U h]
  apply sum_congr rfl
  intro a _
  by_cases he : ∃ τ, shifted D.tag a τ = g
  · obtain ⟨τ,rfl⟩ := he
    rw [D.stationary_sum _ _ _ _ h,localTrace,sum_eq_single_of_mem τ (mem_univ _)]
    · rw [ite_eq_left rfl]
    · intro υ _ hυ
      exact ite_eq_right (fun h' => hυ (shifted_inj _ _ h'))
  · rw [localTrace]
    have hh (τ) : shifted D.tag a τ ≠ g := fun h' => he ⟨τ,h'⟩
    simp [D.moved _ _ _ _ _ g he,hh]

/-- Multiplicativity with the original bidegrees and the same alphabet. -/
theorem frob_product (hf : FactorialInput K B) (n : ℕ) :
    D.frob K n = ∏ i, (D.diagram i).frob K n := by
  apply D.product_of_induced
  apply D.induced_trace
  intro i
  exact hf {j | D.tag j = i} _ (D.piece_injective i) (D.piece_lower i)

end Packed

end Bicumulants

end
end CommutingLifts
