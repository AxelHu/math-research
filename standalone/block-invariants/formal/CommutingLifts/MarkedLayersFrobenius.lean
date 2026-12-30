module
public import CommutingLifts.MarkedLayersPower
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Commuting pairs in a Frobenius group with abelian kernel
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MarkedLayers

open Finset
open scoped Classical

namespace Frobenius

open SemidirectProduct

variable {A C : Type*} [CommGroup A] [CommGroup C]
variable (ρ : C →* MulAut A)

def free : Prop := ∀ i, i ≠ (1 : C) → ∀ x, ρ i x = x → x = 1

def shift (i : C) (x : A) : A := x / ρ i x

theorem commute_shifts (i j : C) (x : A) :
    shift ρ i (shift ρ j x) = shift ρ j (shift ρ i x) := by
  have h : ρ i (ρ j x) = ρ j (ρ i x) := by
    change (ρ i * ρ j) x = (ρ j * ρ i) x
    rw [← map_mul, ← map_mul, mul_comm]
  simp only [shift, map_div, h]
  exact div_div_div_comm _ _ _ _

theorem criterion (x y : A) (i j : C) :
    Commute (⟨x,i⟩ : A ⋊[ρ] C) ⟨y,j⟩ ↔ shift ρ j x = shift ρ i y := by
  unfold shift
  rw [div_eq_div_iff_mul_eq_mul]
  exact ⟨fun h => congrArg SemidirectProduct.left h.eq, fun h => SemidirectProduct.ext h
    (mul_comm i j)⟩

theorem translate (x : A) (i : C) :
    (⟨shift ρ i x, i⟩ : A ⋊[ρ] C) = inl x * inr i * (inl x)⁻¹ := by
  apply SemidirectProduct.ext <;> simp [shift, div_eq_mul_inv]

def solutions (i j : C) :=
  {z : A × A // Commute (⟨z.1,i⟩ : A ⋊[ρ] C) ⟨z.2,j⟩}

def param (i j : C) (x : A) : solutions ρ i j :=
  ⟨(shift ρ i x, shift ρ j x), (criterion _ _ _ _ _).mpr (commute_shifts ρ j i x)⟩

def atOne : A × A ≃ solutions ρ 1 1 where
  toFun z := ⟨z, by rw [criterion]; simp [shift]⟩
  invFun z := z.val
  left_inv _ := rfl
  right_inv _ := rfl

variable (hf : free ρ)
include hf

theorem shift_inj (i : C) (hi : i ≠ 1) : Function.Injective (shift ρ i) := by
  intro x y h
  apply div_eq_one.mp
  apply hf _ hi
  rw [map_div, eq_comm, div_eq_div_iff_mul_eq_mul, mul_comm (ρ i x)]
  exact div_eq_div_iff_mul_eq_mul.mp h

variable [Finite A]

theorem solution (i j : C) (h : i ≠ 1 ∨ j ≠ 1) :
    Function.Bijective (param ρ i j) := by
  constructor
  · intro x y he
    rcases h with hi | hj
    · exact shift_inj ρ hf i hi (congrArg (fun z => z.val.1) he)
    exact shift_inj ρ hf j hj (congrArg (fun z => z.val.2) he)
  rintro ⟨⟨x,y⟩, hxy⟩
  have eq := (criterion ρ x y i j).mp hxy
  rcases h with hi | hj
  · obtain ⟨t, ht⟩ := Finite.surjective_of_injective (shift_inj ρ hf i hi) x
    refine ⟨t, Subtype.ext (Prod.ext ht ?_)⟩
    apply shift_inj ρ hf i hi
    change shift ρ i (shift ρ j t) = shift ρ i y
    rw [commute_shifts, ht, eq]
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective (shift_inj ρ hf j hj) y
  refine ⟨t, Subtype.ext (Prod.ext ?_ ht)⟩
  apply shift_inj ρ hf j hj
  change shift ρ j (shift ρ i t) = shift ρ j x
  rw [commute_shifts, ht, eq]

variable (σ : C →* MulAut A) (hg : free σ)
include hg

theorem same_profile {Ω : Type*} [Group Ω]
    (f : (A ⋊[ρ] C) →* Ω) (g : (A ⋊[σ] C) →* Ω)
    (k : ∀ a, f (inl a) = g (inl a))
    (c : Ω) (l : ∀ i, c * f (inr i) * c⁻¹ = g (inr i)) (i j : C) :
    ∃ e : solutions ρ i j ≃ solutions σ i j, ∀ z, ∃ b : Ω,
      b * f ⟨z.val.1,i⟩ * b⁻¹ = g ⟨(e z).val.1,i⟩ ∧
      b * f ⟨z.val.2,j⟩ * b⁻¹ = g ⟨(e z).val.2,j⟩ := by
  by_cases h : i = 1 ∧ j = 1
  · rcases h with ⟨rfl, rfl⟩
    refine ⟨(atOne ρ).symm.trans (atOne σ), fun z => ⟨1, ?_, ?_⟩⟩
    · rw [one_mul, inv_one, mul_one]
      exact k _
    rw [one_mul, inv_one, mul_one]
    exact k _
  have hne : i ≠ 1 ∨ j ≠ 1 := not_and_or.mp h
  let e := Equiv.ofBijective _ (solution ρ hf i j hne)
  let d := Equiv.ofBijective _ (solution σ hg i j hne)
  refine ⟨e.symm.trans d, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := e.surjective z
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  have both (u : C) :
      (g (inl x) * c * (f (inl x))⁻¹) * f ⟨shift ρ u x, u⟩ *
        (g (inl x) * c * (f (inl x))⁻¹)⁻¹ = g ⟨shift σ u x,u⟩ := by
    rw [translate, translate, map_mul, map_mul, map_inv, map_mul g, map_mul g, map_inv g,
      ← l, mul_inv_rev, mul_inv_rev, inv_inv]
    simp only [mul_assoc, inv_mul_cancel_left]
  exact ⟨_, both i, both j⟩

end Frobenius

end MarkedLayers

end
end CommutingLifts
