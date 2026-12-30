module
public import PriceParity.TwoSquares

@[expose] public section

/-!
# Applying the two-square identity to a single endomorphism

Use only the ring generated over the integers. This is essential
when the pairing is biadditive but not bilinear over the entire
alphabet field.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

variable {R : Type*} [Ring R] {x y z : R}

lemma commutes_generated (h : Commute x y) (hz : z ∈ Subring.closure ({y} : Set R)) :
    Commute x z := by
  induction hz using Subring.closure_induction with
  | mem w hw => exact (Set.mem_singleton_iff.mp hw).symm ▸ h
  | zero => exact Commute.zero_right _
  | one => exact Commute.one_right _
  | add a b _ _ ha hb => exact ha.add_right hb
  | neg a _ ha => exact ha.neg_right
  | mul a b _ _ ha hb => exact ha.mul_right hb

lemma generated_commute (hx : x ∈ Subring.closure ({z} : Set R))
    (hy : y ∈ Subring.closure ({z} : Set R)) : Commute x y :=
  commutes_generated (commutes_generated (Commute.refl z) hx).symm hy

abbrev generatedRing (x : R) : CommRing (Subring.closure ({x} : Set R)) where
  mul_comm a b := Subtype.ext (generated_commute a.property b.property)

lemma subring_unit {S : Subring R} [Finite S] {a : S} (h : IsUnit (a.val : R)) :
    IsUnit a := by
  have he : Function.Injective (fun u : S => a*u) := fun b c hbc =>
    Subtype.ext (h.mul_right_inj.mp (congrArg Subtype.val hbc))
  obtain ⟨u,hu⟩ := Finite.injective_iff_surjective.mp he 1
  exact IsUnit.of_mul_eq_one u hu

theorem generated_squares [Finite R] (h : IsUnit (2 : R)) (hx : IsUnit x) :
    ∃ a b : R, a ∈ Subring.closure ({x} : Set R) ∧
      b ∈ Subring.closure ({x} : Set R) ∧ a ^ 2 + b ^ 2 = x := by
  let S := Subring.closure ({x} : Set R)
  let _ := generatedRing x
  let u : S := ⟨x,Subring.subset_closure rfl⟩
  have hh : IsUnit (2 : S) := subring_unit (by
    change IsUnit (S.subtype 2)
    rw [map_ofNat]
    exact h)
  obtain ⟨a,b,he⟩ := ring_two_squares hh (subring_unit (a := u) hx)
  refine ⟨a,b,a.property,b.property,?_⟩
  have hw := congrArg S.subtype he
  rw [map_add,map_pow,map_pow] at hw
  exact hw

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]

lemma two_end_unit (h : (2 : K) ≠ 0) : IsUnit (2 : End K X) := by
  have he : (2 : End K X) = (LinearEquiv.smulOfNeZero K X 2 h).toLinearMap := by
    apply LinearMap.ext
    intro x
    rw [← one_add_one_eq_two,LinearMap.add_apply]
    change x + x = (2 : K) • x
    rw [two_smul]
  rw [he,End.isUnit_iff]
  exact (LinearEquiv.smulOfNeZero K X 2 h).bijective


end
end PhasePrices.Parity
