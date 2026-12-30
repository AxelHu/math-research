module
public import CommutingLifts.BicumulantsBlockInverse

/-!
# How a permutation fixing one allocation acts on its monomials
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Fibres Frobenius

namespace Fibres
variable {B G : Type*} (t : B → G) (a : Allocation t)

theorem shifted_inj : Function.Injective (shifted t a) := by
  intro τ υ h
  exact pack_injective t (mul_left_cancel (mul_right_cancel h))

theorem fixed {g : Perm B} (h : a.val ∘ g.symm = a.val) :
    ∃ τ, shifted t a τ = g := by
  have he (i) : a.val (g (place t a i)) = t i := by
    simpa [place_spec] using (congrFun h (g (place t a i))).symm
  obtain ⟨τ,hτ⟩ := preimage t a (g * place t a) he
  exact ⟨τ,by rw [shifted,hτ,mul_inv_cancel_right]⟩

theorem inverse_at (τ : Internal t) (i : G) (b : Piece t i) :
    (shifted t a τ).symm (place t a b.val) = place t a ((τ i)⁻¹ b).val := by
  apply (shifted t a τ).injective
  simp [shifted,Perm.mul_apply,on_piece]

end Fibres

namespace Packed
variable {B G : Type*} (D : Packed B G) (a : Allocation D.tag) (u : D.Powers)

theorem act_assignment (τ : Internal D.tag) :
    (D.assign a u).act (shifted D.tag a τ)⁻¹ =
      D.assign a fun i => u i ∘ (τ i).symm := by
  have he (i : G) (b : Piece D.tag i) :
      ((D.assign a u).act (shifted D.tag a τ)⁻¹).whereTo (place D.tag a b.val) =
        (D.assign a u).whereTo (place D.tag a b.val) ∧
      ((D.assign a u).act (shifted D.tag a τ)⁻¹).exp (place D.tag a b.val) =
        (D.assign a (fun i => u i ∘ (τ i).symm)).exp (place D.tag a b.val) := by
    simp [Word.act,assign,inverse_at,place_spec,b.property,D.restrict]
    exact ((τ i).symm b).property
  have hw : ((D.assign a u).act (shifted D.tag a τ)⁻¹).whereTo =
      (D.assign a u).whereTo := by
    funext j
    obtain ⟨b,rfl⟩ := (place D.tag a).surjective j
    exact (he _ ⟨b,rfl⟩).1
  have hp : ((D.assign a u).act (shifted D.tag a τ)⁻¹).exp =
      (D.assign a (fun i => u i ∘ (τ i).symm)).exp := by
    funext j
    obtain ⟨b,rfl⟩ := (place D.tag a).surjective j
    exact (he _ ⟨b,rfl⟩).2
  exact congrArg₂ Word.mk hw hp

theorem assign_weight [Fintype B] [Fintype G] :
    (D.assign a u).wt = ∑ i, ∑ b, u i b := by
  rw [Word.wt,← Equiv.sum_comp (place D.tag a)]
  simp only [assign,Equiv.Perm.inv_def,Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv D.tag),Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun b _ => D.restrict u b

end Packed

end Bicumulants

end
end CommutingLifts
