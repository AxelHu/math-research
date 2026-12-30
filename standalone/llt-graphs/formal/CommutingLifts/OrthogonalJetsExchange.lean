module
public import CommutingLifts.OrthogonalJetsPeriodic

/-!
# Changing the parity, the image on the special fibre and the overlap count
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrthogonalJets

open Finset
open scoped Classical

namespace Periodic

variable {R : Type*} [CommRing R] {C : ℕ → Type*} [∀ i, AddCommGroup (C i)]
  [∀ i, Module R (C i)]

namespace Strip

variable (B : Strip R C)

/-- Swap the two places in the period. -/
def swap : Strip R C where
  d := B.d
  u := B.v
  v := B.u
  dd := B.dd
  uv := B.vu
  vu := B.uv
  du := B.dv
  dv := B.du

variable {B} {n : ℕ}

/-- With the opposite row parity, a total kernel element reduces to
the image of the complementary map, and every such image lifts.
Here membership after reduction is expressed using the sum of a
horizontal boundary and a multiple of the parameter. -/
theorem maximal_overlap (h : B.swap.ExactAwayFromOne n) (x : C 0) (s : R) :
    (∃ y t, B.u 0 y ∈ LinearMap.range (B.d 0) ∧
      x - y - s • t ∈ LinearMap.range (B.d 0)) ↔
    (∃ z t, x - B.v 0 z - s • t ∈ LinearMap.range (B.d 0)) := by
  constructor
  · rintro ⟨y, t, hy, ht⟩
    obtain ⟨z, hz⟩ := cokernel h y hy
    refine ⟨z, t, ?_⟩
    change y - B.v 0 z ∈ LinearMap.range (B.d 0) at hz
    rw [show x - B.v 0 z - s • t = (x - y - s • t) + (y - B.v 0 z) by abel]
    exact (LinearMap.range _).add_mem ht hz
  · rintro ⟨z, t, ht⟩
    exact ⟨B.v 0 z, t, by rw [B.uv]; exact Submodule.zero_mem _, ht⟩

end Strip

end Periodic

namespace Overlap

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem bounds (I J : Finset ι) :
    I.card + J.card - Fintype.card ι ≤ (I ∩ J).card ∧
      (I ∩ J).card ≤ min I.card J.card := by
  have := card_union_add_card_inter I J
  have := card_le_univ (I ∪ J)
  exact ⟨by omega, le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)⟩

theorem singleton (I : Finset ι) (p : ι) (hI : 0 < I.card)
    (hJ : I.card < Fintype.card ι) :
    (I ∩ {p}).card = if p ∈ I then min I.card ({p} : Finset ι).card
        else I.card + ({p} : Finset ι).card - Fintype.card ι := by
  by_cases h : p ∈ I
  · rw [ite_eq_left h, inter_eq_right.mpr (singleton_subset_iff.mpr h), card_singleton]
    omega
  · rw [ite_eq_right h, disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr h),
      card_empty, card_singleton]
    omega

theorem complement (I : Finset ι) (p : ι) (hI : 0 < I.card)
    (hJ : I.card < Fintype.card ι) :
    (I ∩ ({p} : Finset ι)ᶜ).card =
      if p ∈ I then I.card + (({p} : Finset ι)ᶜ).card - Fintype.card ι
      else min I.card (({p} : Finset ι)ᶜ).card := by
  have h : I ∩ ({p} : Finset ι)ᶜ = I.erase p := by
    ext
    simp [and_comm]
  rw [h, card_compl, card_singleton]
  by_cases hp : p ∈ I
  · rw [ite_eq_left hp, card_erase_of_mem hp]
    omega
  · rw [ite_eq_right hp, erase_eq_of_notMem hp]
    omega

theorem remaining_depth {r i h : ℕ} (hi : 2 ≤ i) (hi' : i < r) (hh : r+3 ≤ h) :
    i-1 ≤ (h-5)-(r-1-i) ∧ 0 < (h-5)-(r-1-i) := by omega

end Overlap

end OrthogonalJets

end
end CommutingLifts
