module
public import CommutingLifts.PrismArcsBlocks

/-!
# Homology shifts on the actual step quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

namespace Board

variable {R : Type*} [CommRing R] (p : Board R)

variable (i : Bool)

variable (S : Type*) [CommRing S] [Algebra S R]

theorem cycle_up (z : p.Step × p.Step) :
    z ∈ (p.up.homology i S).hi ↔
      p.reducePair i S z ∈ (p.homology (!i) S).hi ∧ (p.block i z).2.2 = 0 := by
  rw [hom_hi,hom_hi,← (p.block_injective (!i)).eq_iff,block_diff,block_zero]
  change _ = ((0 : R × R),0,0) ↔ p.diff (!i) (p.block i z).1 = 0 ∧ _
  simp

theorem boundary_up (z : p.Step × p.Step) :
    z ∈ (p.up.homology i S).lo ↔
      p.reducePair i S z ∈ (p.homology (!i) S).lo ∧ (p.block i z).2.2 = 0 := by
  rw [hom_lo,hom_lo,Bool.not_not]
  change _ ↔ (∃ w, p.diff i w = (p.block i z).1) ∧ _
  have eq := p.block_diff (!i)
  simp only [Bool.not_not] at eq
  constructor
  · rintro ⟨w,rfl⟩
    rw [eq]
    exact ⟨⟨-(p.block (!i) w).1,p.diff_neg _ _⟩,rfl⟩
  · rintro ⟨⟨w,hw⟩,hz⟩
    refine ⟨p.assemble (!i) (-w) 0 (-(p.block i z).2.1),?_⟩
    apply p.block_injective i
    rw [eq,block_assemble,diff_neg,neg_neg,neg_neg,hw,← hz]

theorem reduce_cycle (z) (hz : z ∈ (p.up.homology i S).hi) :
    p.reducePair i S z ∈ (p.homology (!i) S).hi := ((p.cycle_up i S z).mp hz).1

theorem reduce_exact (z) (hz : z ∈ (p.up.homology i S).hi) :
    p.reducePair i S z ∈ (p.homology (!i) S).lo ↔ z ∈ (p.up.homology i S).lo := by
  rw [boundary_up]
  exact (and_iff_left ((p.cycle_up i S z).mp hz).2).symm

theorem reduce_onto (z) (hz : z ∈ (p.homology (!i) S).hi) :
    ∃ a ∈ (p.up.homology i S).hi, p.reducePair i S a - z ∈ (p.homology (!i) S).lo := by
  refine ⟨p.assemble i z 0 0,?_,?_⟩
  · rw [cycle_up]
    simp [reducePair,hz]
  · simp [reducePair]

def period : (p.up.homology i S).Space ≃ₗ[S] (p.homology (!i) S).Space :=
  (p.up.homology i S).equiv _ (p.reducePair i S)
    (p.reduce_cycle i S) (p.reduce_exact i S) (p.reduce_onto i S)

theorem period_apply (z : (p.up.homology i S).hi) :
    p.period i S ((p.up.homology i S).cls z) =
      (p.homology (!i) S).cls ⟨p.reducePair i S z,p.reduce_cycle i S z z.property⟩ := rfl

theorem reduce_center (z : p.Step) : p.reducePair true S (z,0) = (z.h,z.g) := by
  simp [reducePair,block,parts,colX,colY]

end Board

end PrismArcs

end
end CommutingLifts
