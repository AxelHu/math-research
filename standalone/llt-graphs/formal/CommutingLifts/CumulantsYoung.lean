module
public import CommutingLifts.CumulantsInventory

/-!
# Young averaging on word inventories without dividing by any order
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Stock
open Equiv Matrix MvPolynomial Finset
open scoped Classical

variable {V L M N K : Type*} [CommRing K] {A : Stock V L} {B : Stock V M} {D : Stock V N}

variable [Fintype V] [LinearOrder V] [Fintype L] [LinearOrder L]

def left (σ : Perm V) (y : (standard V).Word) := std V (σ * (std V).symm y)

omit [Fintype V] [LinearOrder V] in
@[simp] theorem left_std (σ τ : Perm V) : left σ (std V τ) = std V (σ * τ) := by
  rw [left, Equiv.symm_apply_apply]

def action (K : Type*) [CommRing K] (σ : Perm V) :
    Matrix (standard V).Word (standard V).Word K :=
  Matrix.of fun y x => if y = left σ x then 1 else 0

theorem act_nat (K : Type*) [CommRing K] (σ : Perm V) :
    (standard V).Natural (standard V) (action K σ) := by
  intro τ y x
  obtain ⟨a,rfl⟩ := (std V).surjective y
  obtain ⟨b,rfl⟩ := (std V).surjective x
  simp only [action,of_apply,std_act,left_std,Equiv.apply_eq_iff_eq,← mul_assoc,
    mul_right_cancel_iff]

theorem act_id (K : Type*) [CommRing K] (V : Type*) [Fintype V] [LinearOrder V] :
    action K (1 : Perm V) = 1 := by
  apply Matrix.ext
  intro y x
  simp [action,left,Matrix.one_apply]

theorem act_mul_matrix (K : Type*) [CommRing K] (σ τ : Perm V) :
    action K (σ * τ) = action K σ * action K τ := by
  apply Matrix.ext
  intro y x
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (left τ x) (mem_univ _)]
  · simp [action,left,mul_assoc]
  · intro z _ h
    simp [action,h]

def up (K : Type*) [CommRing K] (u : V → L) :
    Matrix (standard V).Word (inventory u).Word K :=
  Matrix.of fun y x => if collapseWord u y = x then 1 else 0

def down (K : Type*) [CommRing K] (u : V → L) := (up K u)ᵀ

omit [LinearOrder V] [Fintype L] in
theorem up_nat (K : Type*) [CommRing K] (u : V → L) :
    (inventory u).Natural (standard V) (up K u) := by
  intro τ y x
  have he (v) : (inventory u).act v τ = (inventory u).act x τ ↔ v = x :=
    ((inventory u).orbit τ).injective.eq_iff
  simp [up,collapse_act,he]

omit [LinearOrder V] [Fintype L] in
theorem down_nat (K : Type*) [CommRing K] (u : V → L) :
    (standard V).Natural (inventory u) (down K u) := fun τ y x => up_nat K u τ x y

omit [Fintype L] in
theorem down_up (K : Type*) [CommRing K] (u : V → L) :
    down K u * up K u =
      ∑ _ : young u, (1 : Matrix (inventory u).Word (inventory u).Word K) := by
  apply Matrix.ext
  intro x y
  rw [Matrix.mul_apply,Matrix.sum_apply]
  by_cases h : x = y
  · subst y
    have he := fiber u x
    rw [Fintype.card_subtype] at he
    simp [down,up,← Finset.sum_filter,Finset.filter_filter,he]
    exact congrArg (fun ft => (@Fintype.card (young u) ft : K)) (Subsingleton.elim _ _)
  · rw [Finset.sum_eq_zero,Finset.sum_eq_zero]
    · intro z _
      simp [h]
    · intro z _
      simp only [down,up,Matrix.transpose_apply,of_apply]
      split_ifs <;> grind

theorem up_down (K : Type*) [CommRing K] (u : V → L) :
    up K u * down K u = ∑ σ : young u, action K σ.val := by
  apply Matrix.ext
  intro x y
  obtain ⟨a,rfl⟩ := (std V).surjective x
  obtain ⟨b,rfl⟩ := (std V).surjective y
  rw [Matrix.mul_apply, Matrix.sum_apply,
    Finset.sum_eq_single_of_mem (label u b) (mem_univ _)]
  · simp only [up,down,Matrix.transpose_apply,Matrix.of_apply,collapse_std,ite_true,mul_one,
      action,left_std,Equiv.apply_eq_iff_eq,same_inventory]
    by_cases h : a * b⁻¹ ∈ young u
    · rw [ite_eq_left h,Finset.sum_eq_single_of_mem (⟨_,h⟩ : young u) (mem_univ _)]
      · simp
      · intro z _ hn
        exact ite_eq_right fun he => hn (Subtype.ext (by
          change z.val = a * b⁻¹
          rw [he,mul_inv_cancel_right]))
    · rw [ite_eq_right h,Finset.sum_eq_zero]
      intro z _
      exact ite_eq_right fun he => h (by rw [he,mul_inv_cancel_right]; exact z.property)
  · intro z _ hn
    simp [down,up,hn.symm]

end Stock

end Cumulants

end
end CommutingLifts
