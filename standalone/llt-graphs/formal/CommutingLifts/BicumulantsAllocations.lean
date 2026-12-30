module
public import CommutingLifts.BicumulantsFibres

/-!
# Splitting a labeling into an allocation and independent internal permutations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv

namespace Fibres
variable {B G : Type*} (t : B → G)

/-- Labels have been assigned to pieces, with any admissible capacities. -/
abbrev Allocation := {a : B → G // ∃ σ : Perm B, ∀ i, a (σ i) = t i}

def place (a : Allocation t) := a.property.choose

theorem place_spec (a : Allocation t) (i) : a.val (place t a i) = t i :=
  a.property.choose_spec i

def forget (σ : Perm B) : Allocation t :=
  ⟨fun i => t (σ⁻¹ i),σ,fun i => congrArg t (Equiv.symm_apply_apply σ i)⟩

theorem valid_iff (a : Allocation t) (σ : Perm B) :
    (∀ i, a.val (σ i) = t i) ↔ forget t σ = a := by
  constructor
  · intro h
    apply Subtype.ext
    funext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    change t (σ⁻¹ (σ i)) = a.val (σ i)
    simp [h]
  · rintro rfl i
    exact congrArg t (Equiv.symm_apply_apply σ i)

theorem preimage (a : Allocation t) (σ : Perm B) (h : ∀ i, a.val (σ i) = t i) :
    ∃ τ, place t a * pack t τ = σ := by
  have hh (i) : t ((place t a)⁻¹ (σ i)) = t i := by
    rw [← place_spec t a ((place t a)⁻¹ (σ i))]
    simp [h]
  obtain ⟨τ,hτ⟩ := reaches t ((place t a)⁻¹ * σ) hh
  exact ⟨τ,by rw [hτ,mul_inv_cancel_left]⟩

def assemble (p : Allocation t × Internal t) := place t p.1 * pack t p.2

theorem assemble_forget (a : Allocation t) (τ : Internal t) :
    forget t (assemble t (a,τ)) = a := by
  apply (valid_iff _ _ _).mp
  intro i
  rw [assemble,Perm.mul_apply,place_spec,keeps t]

def coordinates : Allocation t × Internal t ≃ Perm B := by
  refine Equiv.ofBijective (assemble t) ⟨?_,?_⟩
  · rintro ⟨a,τ⟩ ⟨b,υ⟩ he
    have ha : a = b := (assemble_forget t a τ).symm.trans
      ((congrArg (forget t) he).trans (assemble_forget t b υ))
    subst b
    exact Prod.ext rfl (pack_injective t (mul_left_cancel he))
  · intro σ
    obtain ⟨τ,hτ⟩ := preimage t (forget t σ) σ ((valid_iff _ _ _).mpr rfl)
    exact ⟨(forget t σ,τ),hτ⟩

end Fibres

end Bicumulants

end
end CommutingLifts
