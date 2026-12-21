import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Counting a finite grid in an affine subspace

The point set is given by any finite index set and an injective map.
Slicing on a coordinate which is not constant decreases the dimension.
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

abbrev Space (J : Type*) := EuclideanSpace ℝ J

variable {J E : Type*} [Fintype J]

theorem grid_card (x : E → Space J) (hx : Function.Injective x) (s : Finset E)
    (B : Finset ℝ) (hB : 0 < B.card)
    (hbox : ∀ a ∈ s, ∀ j, x a j ∈ B)
    (U : Submodule ℝ (Space J))
    (hu : ∀ a ∈ s, ∀ b ∈ s, x a - x b ∈ U) :
    s.card ≤ B.card ^ finrank ℝ U := by
  by_cases h : ∀ a ∈ s, ∀ b ∈ s, a = b
  · exact (card_le_one.mpr h).trans (Nat.one_le_pow _ _ hB)
  push Not at h
  obtain ⟨a, ha, b, hb, hne⟩ := h
  have hdiff := (mt PiLp.ext_iff.mpr) (hx.ne hne)
  push Not at hdiff
  obtain ⟨j, hj⟩ := hdiff
  let V := U ⊓ LinearMap.ker (EuclideanSpace.projₗ j : Space J →ₗ[ℝ] ℝ)
  have hv : V < U := by
    refine lt_of_le_not_ge inf_le_left fun h' => hj ?_
    have hz := LinearMap.mem_ker.mp (h' (hu a ha b hb)).2
    change x a j - x b j = 0 at hz
    exact sub_eq_zero.mp hz
  have hlt := Submodule.finrank_lt_finrank_of_lt hv
  have hm : Set.MapsTo (fun i => x i j) (s : Set E) (B : Set ℝ) :=
    fun i hi => hbox i hi j
  calc
    s.card = ∑ c ∈ B, (s.filter fun i => x i j = c).card :=
      card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _c ∈ B, B.card ^ finrank ℝ V := by
      refine sum_le_sum fun c _ => grid_card x hx _ B hB
        (fun i hi => hbox i (mem_filter.mp hi).1) V ?_
      intro i hi l hl
      obtain ⟨hi, hi'⟩ := mem_filter.mp hi
      obtain ⟨hl, hl'⟩ := mem_filter.mp hl
      refine ⟨hu i hi l hl, LinearMap.mem_ker.mpr ?_⟩
      change x i j - x l j = 0
      exact sub_eq_zero.mpr (hi'.trans hl'.symm)
    _ = B.card ^ (finrank ℝ V + 1) := by
      rw [sum_const, smul_eq_mul, pow_succ']
    _ ≤ _ := Nat.pow_le_pow_right hB hlt
termination_by finrank ℝ U
decreasing_by exact hlt

end
end RestrictionMoments
