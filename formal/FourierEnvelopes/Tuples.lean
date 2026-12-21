import FourierEnvelopes.Weak
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Entrywise bounds for products of coefficients
-/

namespace FourierEnvelopes

noncomputable section
open Finset
open scoped Classical

variable {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A]

theorem tuple_energy {v : J → A → ℂ} (hv : ∀ i, ∑ a, ‖v i a‖^2 ≤ 1) :
    (∑ x : J → A, ‖∏ i, v i (x i)‖^2) ≤ 1 := by
  simp_rw [norm_prod, ← prod_pow]
  rw [← Fintype.prod_sum (fun i a => ‖v i a‖^2)]
  exact (prod_le_prod (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun i _ => hv i)).trans (by simp)

theorem tuple_weak {v : J → A → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ i, ∑ a, ‖v i a‖^2 ≤ 1) {i : J} (h : Weak (v i) K) :
    Weak (fun x : J → A => ∏ j, v j (x j)) K := by
  let s := univ.erase i
  let g (z : ↥s → A) := ∏ j : ↥s, v j (z j)
  have hg : ∑ z, ‖g z‖^2 ≤ 1 :=
    tuple_energy (v := fun j : ↥s => v j) (fun j => hv j)
  let f (x : J → A) : (↥s → A) × A := (fun j => x j, x i)
  have hf : Function.Injective f := by
    intro x y he
    funext j
    by_cases hji : j = i
    · subst j
      exact congrArg Prod.snd he
    · exact congrFun (congrArg Prod.fst he) ⟨j, mem_erase.mpr ⟨hji, mem_univ _⟩⟩
  have he : ∀ x : J → A, ∏ j, v j (x j) = g (f x).1 * v i (f x).2 := by
    intro x
    have hp : ∏ j ∈ s, v j (x j) = g (f x).1 :=
      prod_subtype s (fun _ => Iff.rfl) (fun j => v j (x j))
    rw [← hp]
    exact (prod_erase_mul _ _ (mem_univ i)).symm
  have hprod : Weak (fun p : (↥s → A) × A => g p.1 * v i p.2) K :=
    fun t ht => (h.products g t ht).trans (mul_le_of_le_one_right hK hg)
  exact hprod.pull f hf he

end
end FourierEnvelopes
