module
public import CommutingLifts.CollisionsRegular

/-!
# The incidence count and its complement transform
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Equiv Finset Module
open scoped Classical

namespace Boolean
variable {U K : Type*} [LinearOrder U] [Field K] {b r k n : ℕ}


/-- Superpositions over sets containing a prescribed set. -/
theorem larger (D W : Finset U) (h : D.card ≤ b) (x : K) :
    (∑ S ∈ W.powersetCard b, if D ⊆ S then x else 0) =
      if D ⊆ W then ((W.card - D.card).choose (b-D.card) : K) * x else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  by_cases hd : D ⊆ W
  · rw [card_filter_powersetCard_subset D W b hd h,ite_eq_left hd]
  have he : (W.powersetCard b).filter (D ⊆ ·) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro S hS
    obtain ⟨hs,hh⟩ := mem_filter.mp hS
    exact hd (hh.trans (mem_powersetCard.mp hs).1)
  rw [ite_eq_right hd,he,card_empty,Nat.cast_zero,zero_mul]

/-- Summing all b-set equations in a ground set W. -/
theorem inside [CharZero K] (V W : Finset U) (h : W ⊆ V) (ht : r ≤ b) (hw : b ≤ W.card)
    (f : Finset U → K) (hz : ∀ S ∈ V.powersetCard b, ∑ D ∈ S.powersetCard r, f D = 0) :
    ∑ D ∈ W.powersetCard r, f D = 0 := by
  have hn : (((W.card-r).choose (b-r)) : K) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.sub_le_sub_right hw r)).ne'
  refine (mul_eq_zero.mp (show (((W.card-r).choose (b-r)) : K) *
    (∑ D ∈ W.powersetCard r, f D) = 0 from ?_)).resolve_left hn
  rw [mul_sum]
  trans ∑ D ∈ W.powersetCard r, ∑ S ∈ W.powersetCard b, if D ⊆ S then f D else 0
  · refine sum_congr rfl fun D hD => ?_
    obtain ⟨hd,e⟩ := mem_powersetCard.mp hD
    rw [larger D W (e.trans_le ht),ite_eq_left hd,e]
  rw [sum_comm]
  apply sum_eq_zero
  intro S hS
  obtain ⟨hs,e⟩ := mem_powersetCard.mp hS
  rw [← sum_filter, show (W.powersetCard r).filter (· ⊆ S) = S.powersetCard r by
    ext D
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨a.1.trans hs,a.2⟩,a.1⟩⟩]
  exact hz S (mem_powersetCard.mpr ⟨hs.trans h,e⟩)

/-- Inclusion-exclusion on the forbidden labels. -/
theorem avoid (D S V : Finset U) (h : S ⊆ V) :
    ∑ E ∈ D.powerset, (if S ⊆ V \ E then (-1 : K) ^ E.card else 0) =
      if D ⊆ S then 1 else 0 := by
  rw [← sum_filter]
  have he : D.powerset.filter (fun E => S ⊆ V \ E) = (D \ S).powerset := by
    ext E
    simp only [mem_filter,mem_powerset,subset_sdiff,h,true_and]
    rw [disjoint_comm]
  rw [he]
  have hm := congrArg (Int.castRingHom K) (sum_powerset_neg_one_pow_card (x := D \ S))
  simpa only [map_sum,map_pow,map_neg,map_one,map_zero,apply_ite (Int.castRingHom K),
    sdiff_eq_empty_iff_subset] using hm

end Boolean

end Collisions

end
end CommutingLifts
