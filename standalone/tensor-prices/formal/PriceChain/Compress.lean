module
public import PriceChain.Regular

@[expose] public section

/-!
# Compressing a regular series to the image of its successor

The quotient by the kernel is represented by the image. The next
series has strictly smaller dimension when the starting space is
nonzero. Its form in degree j pulls back to the old form in degree
j+1.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {A : Series K E} {P : End K E} {n : ℕ}

def bump (A : Series K E) : Series K E := fun j => A j + A (j+1)

lemma bump_apply (A : Series K E) (j : ℕ) (x y : E) :
    bump A j x y = A j x y + A (j+1) x y := rfl

lemma Regular.unit (r : Regular A P n) (x : E) (h : x + P x = 0) : x = 0 := by
  have hx (j : ℕ) (hj : (P ^ j) x = 0) : x = 0 := by
    induction j with
    | zero => exact hj
    | succ j ih =>
      rw [pow_succ,mul_apply_eq_comp] at hj
      have he := congrArg (⇑(P ^ j)) h
      rw [map_add,hj,add_zero,map_zero] at he
      exact ih he
  exact hx n (r.terminated x n le_rfl)

lemma Regular.smaller [FiniteDimensional K E] (r : Regular A P n)
    (h : 0 < finrank K E) : finrank K (LinearMap.range P) < finrank K E := by
  apply Submodule.finrank_lt
  intro he
  have hi := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp he)
  have hz (x : E) (j : ℕ) (hj : (P ^ j) x = 0) : x = 0 := by
    induction j with
    | zero => exact hj
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp] at hj
      exact ih (hi (hj.trans (map_zero P).symm))
  have hd : finrank K E = 0 :=
    finrank_zero_iff.mpr ⟨fun x y => (hz x n (r.terminated x n le_rfl)).trans
      (hz y n (r.terminated y n le_rfl)).symm⟩
  omega

lemma image_surjective (P : End K E) : Function.Surjective P.rangeRestrict :=
  LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict _)

def imageStep (P : End K E) : End K (LinearMap.range P) :=
  P.rangeRestrict.comp (LinearMap.range P).subtype

theorem Regular.compress (r : Regular A P n) :
    ∃ B : Series K (LinearMap.range P), Regular B (imageStep P) n ∧
      ∀ j x y, B j (P.rangeRestrict x) (P.rangeRestrict y) = A (j+1) x y := by
  obtain ⟨s,hs⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  let B : Series K (LinearMap.range P) := fun j => (A (j+1)).comp s s
  have hu (x : E) : P (s (P.rangeRestrict x)) = P x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (P.rangeRestrict x))
  have hb (j : ℕ) (x y : E) :
      B j (P.rangeRestrict x) (P.rangeRestrict y) = A (j+1) x y := by
    change A (j+1) (s (P.rangeRestrict x)) (s (P.rangeRestrict y)) = _
    rw [← r.left,hu,r.left,← r.right,hu,r.right]
  refine ⟨B,⟨?_,?_,?_,?_,?_⟩,hb⟩
  · constructor
    intro u v
    obtain ⟨x,rfl⟩ := image_surjective P u
    obtain ⟨y,rfl⟩ := image_surjective P v
    rw [hb,hb,← r.left,r.symm.eq,r.right]
  · intro u h
    obtain ⟨x,rfl⟩ := image_surjective P u
    apply Subtype.ext
    apply r.sep
    intro y
    rw [show (P.rangeRestrict x).val = P x from rfl,r.left,← hb]
    exact h _
  · intro j u v
    obtain ⟨x,rfl⟩ := image_surjective P u
    obtain ⟨y,rfl⟩ := image_surjective P v
    change B j (P.rangeRestrict (P x)) (P.rangeRestrict y) = _
    rw [hb,hb,r.left]
  · intro j u v
    obtain ⟨x,rfl⟩ := image_surjective P u
    obtain ⟨y,rfl⟩ := image_surjective P v
    change B j (P.rangeRestrict x) (P.rangeRestrict (P y)) = _
    rw [hb,hb,r.right]
  intro j hj
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  obtain ⟨x,rfl⟩ := image_surjective P u
  obtain ⟨y,rfl⟩ := image_surjective P v
  rw [hb,r.stop (j+1) (by omega)]
  rfl

end
end PhasePrices.Chain
