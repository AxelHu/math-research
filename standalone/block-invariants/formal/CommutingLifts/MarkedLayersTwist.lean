module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.ZMod.Basic

/-!
# The centre of a twisted algebra and the numerical obstruction at the largest vertices
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MarkedLayers

open Finset
open scoped Classical

namespace Twist

open Module
variable {K J : Type*} [Field K]
variable (c : J → J → K)

/-- Symmetry of the row against *all* columns. -/
def regular (x : J) : Prop := ∀ y, c x y = c y x

def supported : Submodule K (J → K) where
  carrier := {a | ∀ x, ¬ regular c x → a x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' ha hb x hx := by simp [ha x hx, hb x hx]
  smul_mem' r a ha x hx := by simp [ha x hx]

variable [Fintype J] [AddCommGroup J]

/-- With no need to assume a particular section or a normalization. -/
def conv (a b : J → K) (z : J) : K := ∑ x, a x * b (z-x) * c x (z-x)

theorem central (a : J → K) :
    (∀ b, conv c a b = conv c b a) ↔ a ∈ supported c := by
  constructor
  · intro h x hx
    by_contra ha
    apply hx
    intro y
    have e := congrFun (h (Pi.single y 1)) (x+y)
    unfold conv at e
    rw [sum_eq_single x, sum_eq_single y] at e
    · simp only [add_sub_cancel_left, add_sub_cancel_right, Pi.single_eq_same,
        mul_one, one_mul] at e
      exact mul_left_cancel₀ ha e
    · intro z _ hz
      simp [hz]
    · simp
    · intro z _ hz
      have hne : x+y-z ≠ y := by
        intro hm
        exact hz (add_right_cancel ((sub_eq_iff_eq_add'.mp hm).symm))
      simp [hne]
    · simp
  intro ha b
  funext z
  let flip : J ≃ J :=
    { toFun := (z-·), invFun := (z-·)
      left_inv := sub_sub_cancel z, right_inv := sub_sub_cancel z }
  unfold conv
  rw [← Equiv.sum_comp flip (fun x => b x * a (z-x) * c x (z-x))]
  apply sum_congr rfl
  intro x _
  change a x * b (z-x) * c x (z-x) = b (z-x) * a (z-(z-x)) * c (z-x) (z-(z-x))
  rw [sub_sub_cancel]
  by_cases h : regular c x
  · rw [h, mul_comm (a x)]
  · rw [ha x h, zero_mul, zero_mul, mul_zero, zero_mul]

omit [Fintype J] [AddCommGroup J] in
def restrict : supported c ≃ₗ[K] ({x // regular c x} → K) where
  toFun a x := a.val x
  invFun b :=
    ⟨fun x => if hx : regular c x then b ⟨x,hx⟩ else 0,
     fun x hx => by simp [hx]⟩
  left_inv a := by
    ext x
    by_cases h : regular c x
    · simp [h]
    · simp [h, a.property x h]
  right_inv b := by
    ext x
    simp [x.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [AddCommGroup J] in
theorem dimension :
    finrank K (supported c) = Fintype.card {x // regular c x} := by
  rw [(restrict c).finrank_eq, finrank_pi]

omit [AddCommGroup J] in
theorem full (h : ∀ x y, c x y = c y x) :
    finrank K (supported c) = Fintype.card J := by
  rw [dimension, Fintype.card_subtype, ← card_univ]
  exact card_filter_eq_iff.mpr fun x _ => h x

omit [AddCommGroup J] in
theorem strict {x y : J} (h : c x y ≠ c y x) :
    finrank K (supported c) < Fintype.card J := by
  rw [dimension]
  exact Fintype.card_subtype_lt (x := x) fun hh => h (hh y)

end Twist

namespace Twist

open Module

variable {A K I : Type*} [CommRing A] [Field K]
variable (ζ : A → K)

def area (x y : A × A) := x.1 * y.2 - y.1 * x.2

variable {J : Type*}

def pulled (f g : J → A × A) (r s : A) (x y : J) : K :=
  ζ (r * ((f x).1 * (f y).2) - s * ((g x).1 * (g y).2))

omit [Field K] in
theorem compare (hinj : Function.Injective ζ) (f g : J → A × A) (r s : A) (x y : J) :
    pulled ζ f g r s x y = pulled ζ f g r s y x ↔
    r * area (f x) (f y) = s * area (g x) (g y) := by
  unfold pulled area
  rw [hinj.eq_iff, mul_sub, mul_sub]
  rw [← sub_eq_zero]
  symm
  rw [← sub_eq_zero]
  apply iff_of_eq
  congr 1
  abel

variable [Fintype I] {Q : I → Type*} [∀ i, Fintype (Q i)]
variable (f g : ∀ i, Q i → A × A)

def total (r s : A) := ∑ i, finrank K (supported (pulled ζ (f i) (g i) r s))

/-- Any number of double cosets and arbitrary local intersections. A single
strict contribution suffices if all the partial matches preserve the form. -/
theorem gap (hinj : Function.Injective ζ)
    (same : ∀ i x y, area (f i x) (f i y) = area (g i x) (g i y))
    {i₀ : I} {a b : Q i₀} (unit : area (g i₀ a) (g i₀ b) = 1)
    {r s : A} (diff : r ≠ s) : total ζ f g r s < total ζ f g r r := by
  have all (i : I) :
      finrank K (supported (pulled ζ (f i) (g i) r r)) = Fintype.card (Q i) := by
    apply full
    intro x y
    rw [compare _ hinj, same]
  apply sum_lt_sum
  · intro i _
    rw [all, dimension]
    apply Fintype.card_subtype_le
  refine ⟨i₀, mem_univ _, ?_⟩
  rw [all]
  apply strict _ (x := a) (y := b)
  rw [ne_eq, compare _ hinj, same, unit, mul_one, mul_one]
  exact diff

end Twist

end MarkedLayers

end
end CommutingLifts
