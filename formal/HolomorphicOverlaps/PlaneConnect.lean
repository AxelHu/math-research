import HolomorphicOverlaps.PlaneSystemLaw
import Mathlib.Logic.Relation

/-!
# Component diameter paid only on first visits of distinct prefix codes

A path may repeat its states arbitrarily often. The proof charges
a distance increment only when its prefix code has not appeared before.
-/

noncomputable section
namespace HolomorphicOverlaps.History
open Finset Relation
open scoped Classical

variable {I X : Type*} {E : I → Prop} {R : I → I → Prop} {code : I → X}
  {x : I → ℂ} {i j : I} {r : ℝ}

def codes [Fintype I] (E : I → Prop) (code : I → X) : Finset X :=
  (univ.filter E).image code

lemma visits (hr : 0 ≤ r) (hi : E i)
    (same : ∀ a, E a → ∀ b, E b → code a = code b → x a = x b)
    (edge : ∀ a b, R a b → E b ∧ ‖x b - x a‖ ≤ r)
    (path : ReflTransGen R i j) :
    ∃ T : Finset X, E j ∧ code j ∈ T ∧ (∀ y ∈ T, ∃ a, E a ∧ code a = y) ∧
      ∀ a, E a → code a ∈ T → ‖x a - x i‖ ≤ T.card * r := by
  induction path with
  | refl =>
    refine ⟨{code i}, hi, mem_singleton_self _, ?_, ?_⟩
    · intro y hy
      exact ⟨i, hi, (mem_singleton.mp hy).symm⟩
    intro a ha hm
    rw [same a ha i hi (mem_singleton.mp hm), sub_self, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hr
  | @tail a b _ hab ih =>
    obtain ⟨T, ha, hTa, hs, hT⟩ := ih
    obtain ⟨hb, hu⟩ := edge a b hab
    by_cases he : code b ∈ T
    · exact ⟨T, hb, he, hs, hT⟩
    refine ⟨insert (code b) T, hb, mem_insert_self _ _, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact ⟨b, hb, rfl⟩
      · exact hs y hy
    intro z hz hZ
    rw [card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rcases mem_insert.mp hZ with h | h
    · rw [same z hz b hb h]
      linarith [norm_sub_le_norm_sub_add_norm_sub (x b) (x a) (x i), hT a ha hTa]
    exact (hT z hz h).trans (le_add_of_nonneg_right hr)

theorem displacement [Fintype I] (hr : 0 ≤ r) (hi : E i)
    (same : ∀ a, E a → ∀ b, E b → code a = code b → x a = x b)
    (edge : ∀ a b, R a b → E b ∧ ‖x b - x a‖ ≤ r)
    (path : ReflTransGen R i j) :
    ‖x j - x i‖ ≤ (codes E code).card * r := by
  obtain ⟨T, hj, hm, hs, hT⟩ := visits hr hi same edge path
  have hh : T ⊆ codes E code := by
    intro y hy
    obtain ⟨a, ha, he⟩ := hs y hy
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, he⟩
  exact (hT j hj hm).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hh)) hr)

end HolomorphicOverlaps.History
