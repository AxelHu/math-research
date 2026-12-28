module
public import CommutingLifts.CollisionsReconstruct

/-!
# Degree bounds for products and contractions of separated words
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ColorTable Cumulants.Blocks
open MvPolynomial Matrix Equiv Finset
open scoped Classical

namespace Split

variable {K T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [LinearOrder L] [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [Field K]
    (g : Grid V C T) {s : ℕ} (p : T → Prop)

attribute [local instance high] regionEq


open Filtered Bridge

variable {g} (D : g.Setting s) (π : Part s) {u : T → K}

/-- Products of vectors of bounded degrees have the sum bound across a separated cut. -/
theorem times_low (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (hp : Preserves p (Setoid.comap D.c π)) {n m : ℕ}
    {f : Word (g.Region p) L → K} {k : Word (g.Region (Outside p)) L → K}
    (hf : f ∈ atMost (restrict p D) π (u ∘ Subtype.val) L n)
    (hk : k ∈ atMost (restrict (Outside p) D) π (u ∘ Subtype.val) L m) :
    times g p f k ∈ atMost D π u L (n + m) := by
  apply levels_le p D π hc hg hp u _
  obtain ⟨a,ha,rfl⟩ := hf
  obtain ⟨b,hb,rfl⟩ := hk
  refine ⟨fun ij => a ij.1 * b ij.2,?_,?_⟩
  · rintro ⟨i,j⟩ hij
    change a i * b j = 0
    by_cases hi : weight (restrict p D) π i ≤ n
    · have hj : m < weight (restrict (Outside p) D) π j := by
        unfold costs at hij
        exact lt_of_not_ge (fun hj => (Nat.not_le.mpr hij) (Nat.add_le_add hi hj))
      rw [hb _ hj,mul_zero]
    · rw [ha _ (Nat.lt_of_not_ge hi),zero_mul]
  · funext v
    simp only [times,mulVec,dotProduct,Fintype.sum_prod_type,together,crossed,Matrix.of_apply,
      Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact mul_mul_mul_comm _ _ _ _

theorem times_fixed (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    {f : Word (g.Region p) L → K} {k : Word (g.Region (Outside p)) L → K}
    (hf : f ∈ fixedSpace (restrict p D) (u ∘ Subtype.val) L)
    (hk : k ∈ fixedSpace (restrict (Outside p) D) (u ∘ Subtype.val) L) :
    times g p f k ∈ fixedSpace D u L :=
  times_low p D ⊥ hc hg (preserved p D ⊥ (support_bot p D hc)) hf hk

theorem section_fixed (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    {v : Word V L → K} (hv : v ∈ fixedSpace D u L)
    (y : Word (g.Region (Outside p)) L) :
    sectionAt g p y v ∈ fixedSpace (restrict p D) (u ∘ Subtype.val) L :=
  section_mem p D ⊥ hc hg (preserved p D ⊥ (support_bot p D hc))
    (bottom_point D hc u) 0 hv y

end Split

end Collisions

end
end CommutingLifts
