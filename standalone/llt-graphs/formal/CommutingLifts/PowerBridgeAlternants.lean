module
public import CommutingLifts.PairedFlagsMatching
public import CommutingLifts.PowerBridgeDescent

/-!
# The two-wedge cancellation at each closing position
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PowerBridge

open Finset
open scoped Classical

namespace Flags

open PairedFlags.Newton PowerSeries Matrix

variable {R ι : Type*} [CommRing R] [DecidableEq ι] [Fintype ι]

/-- On the first wedge use the linear factor rather than its inverse. -/
def direct (z : ι → R) (s : Finset ι) (M : Matrix ι ι R) :
    Matrix ι ι R⟦X⟧ :=
  Matrix.of fun i j => (if j ∈ s then lin (z i) else 1) * C (M i j)

theorem term (z : ι → R) (s : Finset ι)
    (M : Matrix ι ι R) (σ : Equiv.Perm ι) :
    ∏ j, direct z s M (σ j) j =
      (∏ i ∈ s.image σ, lin (z i)) * C (∏ j, M (σ j) j) := by
  simp only [direct, Matrix.of_apply, prod_mul_distrib, map_prod]
  rw [prod_image σ.injective.injOn]
  simp

/-- Each low spectral row of M comes from a transformed first column, while
every transformed second column of N goes into a low spectral row. -/
theorem two_wedges (z : ι → R) (s t low : Finset ι) (M N : Matrix ι ι R)
    (hl : ∀ i ∈ low, ∀ j ∉ s, M i j = 0)
    (hr : ∀ j ∈ t, ∀ i ∉ low, N i j = 0)
    (m : ℕ) (hm : s.card - t.card < m) :
    coeff m ((direct z s M).det * (move z t N).det) = 0 := by
  rw [Matrix.det_apply', Finset.sum_mul, map_sum]
  apply sum_eq_zero
  intro σ _
  rw [term]
  by_cases h : low ⊆ s.image σ
  · have hn : ∀ j ∈ t, ∀ i ∉ s.image σ, N i j = 0 :=
      fun j hj i hi => hr j hj i (fun he => hi (h he))
    have hx := bound z t (s.image σ) N hn m (by
      rwa [card_image_of_injective _ σ.injective])
    rw [← map_intCast (C (R := R)) (σ.sign : ℤ)]
    rw [show ∀ a b c d : R⟦X⟧, a * (b * c) * d = (b*d)*(a*c)
      from fun _ _ _ _ => by ring, ← map_mul, coeff_mul_C, hx, zero_mul]
  · obtain ⟨i, hi, hs⟩ := Set.not_subset.mp h
    obtain ⟨j, rfl⟩ := σ.surjective i
    have hj : j ∉ s := fun he => hs (mem_image_of_mem σ he)
    rw [prod_eq_zero (f := fun k => M (σ k) k) (mem_univ j) (hl _ hi j hj)]
    simp

end Flags

end PowerBridge

end
end CommutingLifts
