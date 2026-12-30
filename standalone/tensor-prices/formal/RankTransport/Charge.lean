module
public import SquareRepair.Cube
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Charging independent changes to different atoms

The representatives of the fibres may be chosen arbitrarily.
For concentration we choose a most likely representative.
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


variable {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every independent difference can be assigned one of its endpoints,
with no endpoint charged twice and no distinguished point charged. -/
theorem distinct_endpoints [Fintype E]
    (u v : E → V) (rep : V → V)
    (hi : LinearIndependent K (fun e => v e - u e)) (he : ∀ e, rep (u e) = rep (v e)) :
    ∃ g : E → V, Function.Injective g ∧
      ∀ e, (g e = u e ∨ g e = v e) ∧ g e ≠ rep (g e) := by
  classical
  let t (e : E) := ({u e, v e} : Finset V).filter (fun x => x ≠ rep x)
  suffices hs : ∀ s : Finset E, s.card ≤ (s.biUnion t).card by
    obtain ⟨g,hg,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hs
    refine ⟨g,hg,fun e => ?_⟩
    simpa [t] using hmem e
  intro s
  let B := s.biUnion t
  let a (x : B) := x.val - rep x.val
  let U := span K (Set.range a)
  have hmem (e : E) (he : e ∈ s) (x : V) (hx : x = u e ∨ x = v e) :
      x - rep x ∈ U := by
    by_cases h : x = rep x
    · rw [sub_eq_zero.mpr h]; exact zero_mem _
    have hm : x ∈ B := mem_biUnion.mpr ⟨e,he,by simp [t,h,hx]⟩
    exact subset_span (Set.mem_range_self (f := a) ⟨x,hm⟩)
  have hle : span K (Set.range ((fun e => v e - u e) ∘ (Subtype.val : s → E))) ≤ U := by
    refine span_le.mpr ?_
    rintro _ ⟨e,rfl⟩
    have h := U.sub_mem (hmem e e.property _ (.inr rfl)) (hmem e e.property _ (.inl rfl))
    rw [he e, sub_sub_sub_cancel_right] at h
    exact h
  have : Module.Finite K U := Module.Finite.span_of_finite K (Set.finite_range a)
  have hdim := Submodule.finrank_mono hle
  rw [finrank_span_eq_card (hi.comp _ Subtype.val_injective), Fintype.card_coe] at hdim
  exact hdim.trans ((finrank_range_le_card (R := K) a).trans_eq (Fintype.card_coe B))

/-- For a probability law, the mass at distinguished points is controlled
by the sum of the edge weights. -/
theorem fixed_mass [Fintype E] [Fintype V] (u v : E → V) (rep : V → V)
    (hi : LinearIndependent K (fun e => v e - u e)) (he : ∀ e, rep (u e) = rep (v e))
    (P : V → ℝ) (w : E → ℝ)
    (hp : ∀ x, 0 ≤ P x) (hP : ∑ x, P x = 1)
    (hu : ∀ e, w e ≤ P (u e)) (hv : ∀ e, w e ≤ P (v e)) :
    (∑ x, if x = rep x then P x else 0) ≤ 1 - ∑ e, w e := by
  obtain ⟨g, hg, hs⟩ := distinct_endpoints u v rep hi he
  have hm : (∑ e, w e) ≤ ∑ x ∈ univ with ¬ x = rep x, P x := by
    calc
      _ ≤ ∑ e, P (g e) := by
        refine sum_le_sum fun e _ => ?_
        rcases (hs e).1 with h|h
        · rw [h]; exact hu e
        · rw [h]; exact hv e
      _ = ∑ x ∈ univ.image g, P x := (sum_image hg.injOn).symm
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hp x)
        intro x hx
        obtain ⟨e,_,rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨mem_univ _, (hs e).2⟩
  rw [← sum_filter, le_sub_iff_add_le, ← hP]
  exact (add_le_add_right hm _).trans_eq (sum_filter_add_sum_filter_not ..)

end
end PhasePrices.RankTransport
