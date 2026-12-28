module
public import CommutingLifts.CumulantsVandermonde
public import CommutingLifts.CumulantsSchur

/-!
# Identification of the signed shifted sum with a coefficient of the determinant product
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

variable {V I : Type*} [Fintype V]

open MvPolynomial
variable {R : Type*} [CommRing R]

open Stock

def enumerate (w : (V → Fin n) → R) : MvPolynomial (Fin n) R :=
  ∑ u, monomial (expVec (freq u)) (w u)

def collect (w : (V → Fin n) → R) (u : V → Fin n) : R :=
  ∑ x : (inventory u).Word, w ((inventory u).read x)

theorem fiber_sum (w : (V → Fin n) → R) (p : (V → Fin n) → Prop)
    [DecidablePred p] (u : V → Fin n) (hp : ∀ v, p v ↔ freq v = freq u) :
    (∑ v, if p v then w v else 0) = collect w u := by
  rw [← sum_filter,collect]
  have e : ∀ v, v ∈ univ.filter p ↔ (inventory u).accepts v := by
    intro v
    rw [mem_filter, and_iff_right (mem_univ _),hp]
    refine ⟨fun he => ?_,?_⟩
    · obtain ⟨g,hg⟩ := same u v he.symm
      exact ⟨g,hg.symm⟩
    · rintro ⟨g,rfl⟩
      exact freq_perm u g
  rw [sum_subtype _ e]
  let d : {v // (inventory u).accepts v} ≃ (inventory u).Word :=
    { toFun := fun v => ⟨toLex v.val,v.property⟩
      invFun := fun v => ⟨ofLex v.val,v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv d _ _ fun _ => rfl

theorem coeff_inventory (w : (V → Fin n) → R) (u : V → Fin n) :
    (enumerate w).coeff (expVec (freq u)) = collect w u := by
  rw [enumerate,MvPolynomial.coeff_sum]
  simp only [coeff_monomial]
  refine fiber_sum w _ u (fun v => ?_)
  exact ⟨fun e => Finsupp.equivFunOnFinite.symm.injective e.symm,
    fun e => congrArg expVec e.symm⟩

theorem inventory_shift (w : (V → Fin n) → R) (a : Fin n → ℕ)
    (σ : Perm (Fin n)) :
    (monomial (expVec (deltaVec ∘ σ)) 1 * enumerate w).coeff (shifted a) =
      readout a (collect w) σ := by
  rw [enumerate,mul_sum,MvPolynomial.coeff_sum,readout]
  simp only [monomial_mul_monomial,one_mul,coeff_monomial,fits_shift]
  split
  · rename_i h
    apply fiber_sum w _ (Classical.choice h).val
    intro v
    have e := (Classical.choice h).property
    refine ⟨fun k => funext (fun i => Nat.add_right_cancel ((k i).trans (e i).symm)),?_⟩
    intro k
    rw [k]
    exact e
  · rename_i h
    exact sum_eq_zero fun v _ => ite_eq_right (fun hv => h ⟨⟨v,hv⟩⟩)

/-- Genuine determinant extraction on the multivariate filling sum. -/
theorem coefficient (w : (V → Fin n) → R) (a : Fin n → ℕ) :
    schurCoeff a (enumerate w) = Alternant.extract a (collect w) := by
  rw [as_sum,Alternant.extract]
  exact sum_congr rfl fun σ _ => congrArg (sign σ • ·) (inventory_shift w a σ)

end Alternant

end Cumulants

end
end CommutingLifts
