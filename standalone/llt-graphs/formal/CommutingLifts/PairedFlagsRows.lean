module
public import CommutingLifts.PairedFlagsSeries

/-!
# Vanishing above the complementary row count
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PairedFlags

open Finset
open scoped Classical

namespace Newton

open PowerSeries Matrix

variable {R ι : Type*} [CommRing R] [DecidableEq ι] [Fintype ι]

/-- Multiply only the marked columns by the same diagonal resolvent. -/
def move (z : ι → R) (s : Finset ι) (M : Matrix ι ι R) :
    Matrix ι ι R⟦X⟧ :=
  Matrix.of fun i j => (if j ∈ s then geo (z i) else 1) * C (M i j)

theorem permutation_term (z : ι → R) (s : Finset ι)
    (M : Matrix ι ι R) (σ : Equiv.Perm ι) :
    ∏ j, move z s M (σ j) j =
      (∏ i ∈ s.image σ, geo (z i)) * C (∏ j, M (σ j) j) := by
  simp only [move, Matrix.of_apply, prod_mul_distrib, map_prod]
  rw [prod_image σ.injective.injOn]
  simp

theorem bound (z : ι → R) (s t : Finset ι) (M : Matrix ι ι R)
    (h : ∀ j ∈ s, ∀ i ∉ t, M i j = 0)
    (m : ℕ) (hm : t.card - s.card < m) :
    coeff m ((∏ i ∈ t, lin (z i)) * (move z s M).det) = 0 := by
  rw [Matrix.det_apply', Finset.mul_sum, map_sum]
  apply sum_eq_zero
  intro σ _
  rw [permutation_term]
  by_cases hst : s.image σ ⊆ t
  · have he := vanish_prod z (t \ s.image σ) m (by
      rw [card_sdiff_of_subset hst, card_image_of_injective _ σ.injective]
      exact hm)
    rw [← map_intCast (C (R := R)) (σ.sign : ℤ)]
    rw [show ∀ a b c d : R⟦X⟧, a * (b * (c * d)) = (a*c)*(b*d)
        from fun _ _ _ _ => by ring, cancel_on z _ _ hst, ← map_mul,
        coeff_mul_C, he, zero_mul]
  · obtain ⟨i,hi,ht⟩ := Set.not_subset.mp hst
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [prod_eq_zero (f := fun h => M (σ h) h) (mem_univ j) (h j hj _ ht)]
    simp

end Newton

end PairedFlags

end
end CommutingLifts
