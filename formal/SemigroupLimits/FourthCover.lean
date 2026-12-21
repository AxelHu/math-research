import SemigroupLimits.Cover
import SemigroupLimits.Polynomial

/-!
# From a finite cover of zero sums to a Fourier fourth-moment estimate
-/

namespace SemigroupLimits

noncomputable section
open Finset
open scoped Classical ComplexConjugate

variable {B : Type*} [Fintype B]

theorem sum_four {M : Type*} [AddCommMonoid M] (F : (Fin 4 → B) → M) :
    ∑ v, F v = ∑ i, ∑ j, ∑ a, ∑ b,
      F (head i (head j (head a (head b Fin.elim0)))) := by
  rw [sum_head]
  apply sum_congr rfl
  intro i _
  rw [sum_head]
  apply sum_congr rfl
  intro j _
  rw [sum_head]
  apply sum_congr rfl
  intro a _
  rw [sum_head]
  apply sum_congr rfl
  intro b _
  exact Fintype.sum_unique _

theorem fourth_le_quartet (k : B → ℤ) (v : B → ℂ) :
    fourth (poly k v) ≤ ∑ x, if quartet k x then ∏ i, ‖v (x i)‖ else 0 := by
  rw [poly_fourth_expansion, sum_four]
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro i _
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro j _
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro a _
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro b _
  rw [Fin.prod_univ_four]
  by_cases h : k i + k j = k a + k b
  · rw [if_pos h, if_pos (by exact h)]
    change _ ≤ ‖v i‖ * ‖v j‖ * ‖v a‖ * ‖v b‖
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul, ← mul_assoc]
  · rw [if_neg h, if_neg (by exact h), norm_zero]

theorem Covers.fourth_bound {n : ℕ} {A T : Type*} [Fintype A] [Fintype T]
    {P : T → Pattern n (Fin 4) A B} {k : B → ℤ} (h : Covers P (quartet k))
    (d : A) (hk : Function.Injective k) (v : B → ℂ) :
    fourth (poly k v) ≤ Fintype.card T * (energy (poly k v))^2 := by
  rw [poly_energy hk]
  exact (fourth_le_quartet k v).trans (h.quartic d _ (fun _ => norm_nonneg _))

end
end SemigroupLimits
