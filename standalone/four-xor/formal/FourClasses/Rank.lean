module

public import FourClasses.Forms
public import FourGame.Duality
public import FourAlgebra.Dual

@[expose] public section

/-! # Image orders and half-rank polarizations, including degenerate forms -/

noncomputable section
namespace FourClasses

open FourGame

variable {G X : Type*} [AddCommGroup G] [AddCommGroup X]

/-- The exponential of the rank, so no logarithm or rounding is needed. -/
def size (A : Pairing G) : ℕ := Nat.card A.range

theorem finite_image [Finite G] (A : Pairing G) : Finite A.range :=
  Finite.of_surjective _ A.rangeRestrict_surjective

attribute [local instance] finite_image

theorem size_le [Finite X] {A : Pairing G} {B : Pairing X} (f : G → X)
    (h : ∀ x y, B (f x) = B (f y) → A x = A y) : size A ≤ size B := by
  choose p hp using (fun z : A.range => (show ∃ x, A x = z.val from z.property))
  let e (z : A.range) := B.rangeRestrict (f (p z))
  apply Nat.card_le_card_of_injective e
  intro x y hxy
  apply Subtype.ext
  rw [← hp, ← hp]
  exact h _ _ (congrArg Subtype.val hxy)

theorem size_pull_le [Finite X] (B : Pairing X) (f : G →+ X) :
    size (pull B f) ≤ size B := by
  apply size_le f
  intro x y h
  apply AddMonoidHom.ext
  intro z
  exact DFunLike.congr_fun h (f z)

variable [Finite G]

theorem size_pos (A : Pairing G) : 0 < size A := Nat.card_pos

omit [Finite G] in
theorem size_eq_one_iff (A : Pairing G) : size A = 1 ↔ A = 0 := by
  rw [size, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨h,_⟩
    apply AddMonoidHom.ext
    intro x
    exact congrArg Subtype.val (h.allEq (A.rangeRestrict x) 0)
  · rintro rfl
    refine ⟨⟨?_⟩,inferInstance⟩
    intro x y
    obtain ⟨a,ha⟩ := x.property
    obtain ⟨b,hb⟩ := y.property
    exact Subtype.ext (ha.symm.trans hb)

theorem size_flip_le (A : Pairing G) : size A.flip ≤ size A := by
  let ψ : AddChar UnitAddCircle ℂ := Circle.coeHom.compAddChar AddCircle.toCircle_addChar
  have hi : Function.Injective ψ :=
    Subtype.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  obtain ⟨_,hc⟩ := FourAlgebra.dual_size (G := A.range) ψ hi
  choose p hp using (fun z : A.flip.range => (show ∃ x, A.flip x = z.val from z.property))
  let e (z : A.flip.range) : A.range →+ Angle :=
    AddMonoidHom.mk' (fun χ : A.range => χ.val (p z)) (by intro f g; rfl)
  refine le_trans (Nat.card_le_card_of_injective e ?_) hc
  intro x y h
  apply Subtype.ext
  rw [← hp, ← hp]
  apply AddMonoidHom.ext
  intro z
  exact DFunLike.congr_fun h (A.rangeRestrict z)

theorem size_flip (A : Pairing G) : size A.flip = size A :=
  le_antisymm (size_flip_le A) (size_flip_le A.flip)

theorem size_sub_le (A B : Pairing G) : size (A - B) ≤ size A * size B := by
  let C := A - B
  choose p hp using (fun z : C.range => (show ∃ x, C x = z.val from z.property))
  let e (z : C.range) := (A.rangeRestrict (p z), B.rangeRestrict (p z))
  unfold size
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective e
  intro x y h
  apply Subtype.ext
  rw [← hp, ← hp]
  exact congrArg₂ (· - ·) (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h)

theorem size_alt_le {A P : Pairing G} (hp : ∀ x y, alt P x y = A x y) :
    size A ≤ size P ^ 2 := by
  have h : A = P - P.flip :=
    AddMonoidHom.ext (fun x => AddMonoidHom.ext fun y => (hp x y).symm)
  rw [h, sq]
  simpa only [size_flip] using size_sub_le P P.flip

/-- Descend an alternating pairing to its nondegenerate image. -/
theorem radical_pairing {A : Pairing G} (ha : ∀ x, A x x = 0) :
    ∃ J : Pairing A.range, Symplectic J ∧
      ∀ x y, J (A.rangeRestrict x) (A.rangeRestrict y) = A x y := by
  choose lift h using (fun z : A.range => (show ∃ x, A x = z.val from z.property))
  have hsk := alternating_skew ha
  have he (z : A.range) (y : G) : z.val (lift (A.rangeRestrict y)) = z.val y := by
    rw [← h z, hsk, h (A.rangeRestrict y)]
    exact (hsk (lift z) y).symm
  let J : Pairing A.range := AddMonoidHom.mk'
    (fun z : A.range => AddMonoidHom.mk' (fun w : A.range => z.val (lift w))
      (by
        intro u v
        change z.val (lift (u+v)) = z.val (lift u) + z.val (lift v)
        rw [← h z, hsk, h, AddSubgroup.coe_add, AddMonoidHom.add_apply,
          neg_add, ← h u, ← h v, ← hsk (lift z), ← hsk (lift z)]))
    (by intro x y; rfl)
  refine ⟨J, symplectic_of_injective J ?_ ?_,fun x y => he (A.rangeRestrict x) y⟩
  · intro x
    change x.val (lift x) = 0
    rw [← h x, ha]
  · intro x y hxy
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro z
    rw [← he x z, ← he y z]
    exact DFunLike.congr_fun hxy (A.rangeRestrict z)

theorem half_polarization {A : Pairing G} (ha : ∀ x, A x x = 0) :
    ∃ P : Pairing G, (∀ x y, alt P x y = A x y) ∧ size P ^ 2 = size A := by
  obtain ⟨J,hj,he⟩ := radical_pairing ha
  obtain ⟨B,hb,⟨w⟩⟩ := hj.polarize
  let P : Pairing G := -(pull B.flip A.rangeRestrict)
  have hp (x y) : alt P x y = A x y := by
    change -B (A.rangeRestrict y) (A.rangeRestrict x) -
      -B (A.rangeRestrict x) (A.rangeRestrict y) = _
    rw [neg_sub_neg, ← alt, hb, he]
  refine ⟨P,hp,le_antisymm ?_ (size_alt_le hp)⟩
  choose p h using (fun z : P.range => (show ∃ x, P x = z.val from z.property))
  let label (z : P.range) := w.label (A.rangeRestrict (p z))
  have hi : Function.Injective label := by
    intro x y hxy
    apply Subtype.ext
    rw [← h x, ← h y]
    apply AddMonoidHom.ext
    intro z
    change -B (A.rangeRestrict z) (A.rangeRestrict (p x)) =
      -B (A.rangeRestrict z) (A.rangeRestrict (p y))
    rw [← w.evaluate, ← w.evaluate]
    exact congrArg (fun t => -w.phase (A.rangeRestrict z) t) hxy
  have hc := Nat.card_le_card_of_injective label hi
  rw [WeylBasis, Nat.card_fin] at hc
  exact (Nat.pow_le_pow_left hc 2).trans_eq hj.square

end FourClasses
end
