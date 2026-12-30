module
public import CommutingLifts.BicumulantsCyclesIndex

/-!
# Independent cycles on the blocks of an allocation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Alternant Stock Fibres

namespace Frobenius
variable {B G : Type*} (t : B → G) (R : Type*) [CommRing R] (n : ℕ)

def letters : (B → Fin n) ≃ ∀ g, Piece t g → Fin n where
  toFun w g i := w i.val
  invFun z i := z (t i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv z := by
    funext g i
    rcases i with ⟨i,rfl⟩
    rfl

theorem inside_young (τ : Internal t) (w : B → Fin n) :
    pack t τ ∈ young w ↔ ∀ g, τ g ∈ young (letters t n w g) := by
  constructor
  · intro h g i
    change w (τ g i).val = w i.val
    rw [← on_piece]
    exact h _
  · intro h i
    exact h (t i) ⟨i,rfl⟩

variable [Fintype B]

theorem cycle_eq (g : Perm B) :
    cycle R n g = ∑ w : B → Fin n, if g ∈ young w then
      AddMonoidAlgebra.single (expVec (freq w)) 1 else 0 := by
  apply sum_congr rfl
  intro w _
  by_cases h : g ∈ young w
  · rw [ite_eq_left h]
    change MvPolynomial.monomial _ (if g ∈ young w then 1 else 0) = _
    rw [ite_eq_left h]
    rfl
  · simp [h]

theorem cycle_conj (s g : Perm B) : cycle R n (s * g * s⁻¹) = cycle R n g := by
  rw [cycle_eq,cycle_eq]
  refine Fintype.sum_equiv (s.symm.arrowCongr (Equiv.refl _)) _ _ fun w => ?_
  change _ = if g ∈ young (w ∘ s) then
    AddMonoidAlgebra.single (expVec (freq (w ∘ s))) 1 else 0
  simp only [conjugate,freq_perm]

variable [Fintype G]

theorem split_freq (w : B → Fin n) :
    (∑ g, expVec (freq (letters t n w g))) = expVec (freq w) := by
  ext i
  rw [_root_.sum_apply]
  have he := Fintype.sum_fiberwise t (fun j => if w j = i then (1:ℕ) else 0)
  refine Eq.trans ?_ (he.trans ?_)
  · apply sum_congr rfl
    intro g _
    refine sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
    intro j _
    by_cases h : w j.val = i <;> simp [letters,h]
  · apply sum_congr rfl
    intro j _
    by_cases h : w j = i <;> simp [h]

section
variable {G : Type*} [Fintype G] {X : G → Type*} [∀ g, Fintype (X g)]
  (R : Type*) [CommRing R] (n : ℕ)

theorem cycle_blocks (τ : ∀ i, Perm (X i)) :
   (∏ g, cycle R n (τ g)) =
      ∑ w : (i : G) → X i → Fin n, if ∀ i, τ i ∈ young (w i) then
        AddMonoidAlgebra.single (∑ g, expVec (freq (w g))) 1 else 0 := by
  change (∏ g, ∑ w : X g → Fin n,
    MvPolynomial.monomial (expVec (freq w)) (if τ g ∈ young w then 1 else 0)) = _
  let W (g : G) (w : X g → Fin n) : R := if τ g ∈ young w then 1 else 0
  let M (g : G) (w : X g → Fin n) : MvPolynomial (Fin n) R :=
    MvPolynomial.monomial (expVec (freq w)) (W g w)
  rw [Fintype.prod_sum M]
  refine sum_congr rfl fun w _ => ?_
  have h := AddMonoidAlgebra.prod_single univ
    (fun g => expVec (freq (w g))) (fun g => W g (w g))
  refine h.trans ?_
  unfold W
  rw [Fintype.prod_ite_zero,prod_const_one]
  split <;> simp

end

theorem cycle_pack (τ : Internal t) :
    cycle R n (pack t τ) = ∏ g, cycle R n (τ g) := by
  rw [cycle_eq,cycle_blocks (X := Piece t)]
  refine @Fintype.sum_equiv _ _ _ ?_ ?_ ?_ (letters t n) _ _ ?_
  intro w
  rw [split_freq]
  by_cases h : pack t τ ∈ young w
  · rw [ite_eq_left h,ite_eq_left ((inside_young _ _ _ _).mp h)]
  · rw [ite_eq_right h,ite_eq_right (mt (inside_young _ _ _ _).mpr h)]

end Frobenius

end Bicumulants

end
end CommutingLifts
