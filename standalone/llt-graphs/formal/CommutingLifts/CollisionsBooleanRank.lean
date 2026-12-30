module
public import CommutingLifts.CollisionsBooleanSum

/-!
# Injectivity of Boolean inclusion up to the complementary level
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Equiv Finset Module
open scoped Classical

namespace Boolean
variable {U K : Type*} [LinearOrder U] [Field K] {b r k n : ℕ}


/-- Full column rank of the inclusion matrix, proved by summing on
complements before doing the change of basis on the small set. -/
theorem injective [CharZero K] (V : Finset U) (ht : r ≤ b) (hw : b+r ≤ V.card)
    (f : Finset U → K) (hz : ∀ S ∈ V.powersetCard b, ∑ D ∈ S.powersetCard r, f D = 0)
    (D : Finset U) (hD : D ∈ V.powersetCard r) : f D = 0 := by
  obtain ⟨hd,e⟩ := mem_powersetCard.mp hD
  trans ∑ S ∈ V.powersetCard r, (if D ⊆ S then 1 else 0 : K) * f S
  · rw [sum_eq_single_of_mem D hD]
    · simp
    intro S hs hn
    have hu := (mem_powersetCard.mp hs).2
    rw [ite_eq_right (fun hh => hn (eq_of_subset_of_card_le hh (hu.trans_le e.ge)).symm),
      zero_mul]
  trans ∑ S ∈ V.powersetCard r,
    ∑ E ∈ D.powerset, if S ⊆ V \ E then (-1 : K)^E.card * f S else 0
  · refine sum_congr rfl fun S hs => ?_
    rw [← avoid D S V (mem_powersetCard.mp hs).1,sum_mul]
    simp only [ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro E hE
  have hm := mem_powerset.mp hE
  have hl := card_le_card hm
  have he : b ≤ (V \ E).card := by
    rw [card_sdiff_of_subset (hm.trans hd)]
    omega
  rw [← sum_filter,show (V.powersetCard r).filter (· ⊆ V \ E) = (V \ E).powersetCard r by
    ext S
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨a.1.trans sdiff_subset,a.2⟩,a.1⟩⟩,
    ← mul_sum,inside V _ sdiff_subset ht he f hz,mul_zero]

end Boolean

end Collisions

end
end CommutingLifts
