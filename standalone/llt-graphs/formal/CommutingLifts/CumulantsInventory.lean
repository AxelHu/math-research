module
public import CommutingLifts.CumulantsIntertwiner

/-!
# Inventories and the Young subgroup torsor on their standardizations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Stock
open Equiv Matrix MvPolynomial Finset
open scoped Classical

variable {V L M N K : Type*} [CommRing K] {A : Stock V L} {B : Stock V M} {D : Stock V N}

/-- Words with the same inventory as a specified word. -/
def inventory (u : V → L) : Stock V L where
  accepts w := ∃ σ : Perm V, w = u ∘ σ
  stable := by
    rintro w ⟨σ,rfl⟩ τ
    exact ⟨σ * τ,rfl⟩

abbrev standard (V : Type*) := inventory (id : V → V)

def label (u : V → L) (σ : Perm V) : (inventory u).Word :=
  ⟨toLex (u ∘ σ),σ,rfl⟩

theorem onto (u : V → L) : Function.Surjective (label u) := by
  rintro ⟨w,σ,h⟩
  exact ⟨σ,Subtype.ext (congrArg toLex h.symm)⟩

theorem faithful (V : Type*) : Function.Bijective (label (id : V → V)) := by
  refine ⟨?_,onto _⟩
  intro a b h
  ext i
  exact congrArg (fun y => (standard V).read y i) h

def std (V : Type*) : Perm V ≃ (standard V).Word :=
  Equiv.ofBijective _ (faithful V)

theorem std_act (σ τ : Perm V) :
    (standard V).act (std V σ) τ = std V (σ * τ) := rfl

def collapseWord (u : V → L) (x : (standard V).Word) :=
  label u ((std V).symm x)

@[simp] theorem collapse_std (u : V → L) (σ : Perm V) :
    collapseWord u (std V σ) = label u σ := by rw [collapseWord,Equiv.symm_apply_apply]

theorem collapse_act (u : V → L) (x : (standard V).Word) (τ : Perm V) :
    collapseWord u ((standard V).act x τ) = (inventory u).act (collapseWord u x) τ := by
  obtain ⟨σ,rfl⟩ := (std V).surjective x
  rw [std_act,collapse_std,collapse_std]
  rfl

def young (u : V → L) : Subgroup (Perm V) where
  carrier := {σ | ∀ i, u (σ i) = u i}
  one_mem' _ := rfl
  mul_mem' ha hb i := (ha _).trans (hb i)
  inv_mem' := by
    intro σ h i
    exact (h (σ⁻¹ i)).symm.trans (by rw [Perm.inv_def,Equiv.apply_symm_apply])

theorem same_inventory (u : V → L) (σ τ : Perm V) :
    label u σ = label u τ ↔ σ * τ⁻¹ ∈ young u := by
  constructor
  · intro h i
    have he : u (σ (τ⁻¹ i)) = u (τ (τ⁻¹ i)) :=
      congrArg (fun x => (inventory u).read x (τ⁻¹ i)) h
    rw [Perm.inv_def,Equiv.apply_symm_apply] at he
    exact he
  · intro h
    apply Subtype.ext
    change toLex (u ∘ σ) = toLex (u ∘ τ)
    congr 1
    funext i
    have he : u ((σ * τ⁻¹) (τ i)) = u (τ i) := h _
    rw [Perm.mul_apply,Perm.inv_def,Equiv.symm_apply_apply] at he
    exact he

variable [Fintype V]

/-- The actual fiber over each repeated word is a Young subgroup torsor. -/
theorem fiber (u : V → L) (x : (inventory u).Word) :
    Fintype.card {y : (standard V).Word // collapseWord u y = x} =
      Fintype.card (young u) := by
  obtain ⟨σ,rfl⟩ := onto u x
  let e : (young u) ≃ {y : (standard V).Word // collapseWord u y = label u σ} :=
    { toFun := fun h => ⟨std V (h.val * σ), by
        rw [collapse_std,same_inventory,mul_inv_cancel_right]
        exact h.property⟩
      invFun := fun y => ⟨(std V).symm y.val * σ⁻¹, (same_inventory u _ _).mp y.property⟩
      left_inv := by
        intro h
        apply Subtype.ext
        simp
      right_inv := by
        intro y
        apply Subtype.ext
        simp }
  exact Fintype.card_congr e.symm

end Stock

end Cumulants

end
end CommutingLifts
