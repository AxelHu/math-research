import FourierEnvelopes.Recovery
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Cost of an intersection of non-pairing events

Each injective projection costs at most one in squared sum. The spare
coordinate saves a full factor of the largest coefficient.
-/

namespace FourierEnvelopes

noncomputable section
open Finset
open scoped Classical

variable {J A : Type*} [Fintype A]
variable {X : Finset (J → A)} {s : Finset J}
variable {v : J → A → ℂ} {δ : ℝ}

theorem Recovers.mass (h : Recovers X s) (hv : ∀ i, ∑ a, ‖v i a‖^2 ≤ 1) :
    ∑ x ∈ X, (∏ i ∈ s, ‖v i (x i)‖)^2 ≤ 1 := by
  let f : (J → A) → (↥s → A) := fun x i => x i
  have hf : Set.InjOn f ↑X := by
    intro x hx y hy hxy
    exact h x hx y hy fun i hi => congrFun hxy ⟨i, hi⟩
  let g (z : ↥s → A) := ∏ i : ↥s, ‖v i (z i)‖^2
  calc
    _ = ∑ z ∈ X.image f, g z := by
      rw [sum_image hf]
      refine sum_congr rfl fun x _ => ?_
      rw [← prod_pow]
      exact prod_subtype s (fun _ => Iff.rfl) (fun i => ‖v i (x i)‖^2)
    _ ≤ ∑ z, g z := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro z _ _
      exact prod_nonneg fun _ _ => sq_nonneg _
    _ = ∏ i : ↥s, ∑ a, ‖v i a‖^2 :=
      (Fintype.prod_sum (fun (i : ↥s) (a : A) => ‖v i a‖^2)).symm
    _ ≤ ∏ _i : ↥s, (1 : ℝ) := prod_le_prod
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (fun i _ => hv i)
    _ = 1 := prod_const_one

variable [DecidableEq J]

theorem projection_product {r : Finset J} (hr : r ⊆ s) (h : Recovers X r)
    (h' : Recovers X (s \ r)) (hv : ∀ i, ∑ a, ‖v i a‖^2 ≤ 1) :
    ∑ x ∈ X, ∏ i ∈ s, ‖v i (x i)‖ ≤ 1 := by
  let f (x : J → A) := ∏ i ∈ r, ‖v i (x i)‖
  let g (x : J → A) := ∏ i ∈ s \ r, ‖v i (x i)‖
  have hp : ∀ x : J → A, ∏ i ∈ s, ‖v i (x i)‖ = f x * g x := by
    intro x
    rw [mul_comm]
    exact (prod_sdiff hr).symm
  simp_rw [hp]
  have hsq : (∑ x ∈ X, f x * g x)^2 ≤ 1 * 1 := by
    apply (sum_mul_sq_le_sq_mul_sq X f g).trans
    exact mul_le_mul (h.mass hv) (h'.mass hv)
      (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
  nlinarith only [hsq]

theorem extra_factor (hv : ∀ i, ∑ a, ‖v i a‖^2 ≤ 1)
    (hδ : 0 ≤ δ) (hmax : ∀ i a, ‖v i a‖ ≤ δ)
    (h : Recovers X s)
    (hN : ∀ i ∈ s, ∃ j ∈ s, i ≠ j ∧ Linked X i j)
    {t u w : J} (ht : t ∈ s) (hu : u ∈ s) (hw : w ∈ s) (htu : t ≠ u)
    (htw : t ≠ w) (huw : u ≠ w) (hu' : Linked X t u) (hw' : Linked X t w) :
    ∑ x ∈ X, ∏ i ∈ s, ‖v i (x i)‖ ≤ δ := by
  obtain ⟨r, hr, h₁, h₂⟩ := spare_vertex h hN hu hw htu htw huw hu' hw'
  calc
    _ ≤ ∑ x ∈ X, δ * ∏ i ∈ s.erase t, ‖v i (x i)‖ := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_prod_erase s (fun i => ‖v i (x i)‖) ht]
      exact mul_le_mul_of_nonneg_right (hmax _ _) (prod_nonneg fun _ _ => norm_nonneg _)
    _ = δ * ∑ x ∈ X, ∏ i ∈ s.erase t, ‖v i (x i)‖ := (mul_sum _ _ _).symm
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (projection_product hr h₁ h₂ hv) hδ
    _ = δ := mul_one _

end
end FourierEnvelopes
