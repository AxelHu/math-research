module
public import CommutingLifts.CumulantsEnumerate

/-!
# Symmetry of a polynomial from the genuine monomial coefficients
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

/-- Symmetry under permutation of variables. -/
def Symmetric (F : MvPolynomial (Fin n) R) := ∀ σ : Perm (Fin n), rename σ F = F

theorem reindex_coeff (F : MvPolynomial (Fin n) R) (σ : Perm (Fin n))
    (r : Fin n → ℕ) :
    (rename σ F).coeff (expVec (r ∘ σ.symm)) = F.coeff (expVec r) := by
  have h : expVec (r ∘ σ.symm) = Finsupp.mapDomain σ (expVec r) := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    ext i
    simp [Finsupp.equivMapDomain_apply]
  rw [h,coeff_rename_mapDomain _ σ.injective]

theorem ext_fun (F G : MvPolynomial (Fin n) R)
    (e : ∀ r, F.coeff (expVec r) = G.coeff (expVec r)) : F = G := by
  apply AddMonoidAlgebra.ext
  ext r
  obtain ⟨b,rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective r
  exact e b

theorem freq_relabel {I : Type*} (σ : Perm I) (u : V → I) :
    freq (σ ∘ u) = freq u ∘ σ.symm := by
  funext i
  unfold freq
  simp only [Function.comp_apply,← σ.eq_symm_apply]

theorem outside (w : (V → Fin n) → R) (r : Fin n → ℕ)
    (h : (∑ i, r i) ≠ Fintype.card V) : (enumerate w).coeff (expVec r) = 0 := by
  rw [enumerate,MvPolynomial.coeff_sum]
  refine sum_eq_zero fun u _ => ?_
  rw [coeff_monomial]
  exact ite_eq_right fun e => h ((congrArg (fun x => ∑ i, x i)
    (show r = freq u from Finsupp.equivFunOnFinite.symm.injective e)).trans (mass u))

theorem symmetric (w : (V → Fin n) → R)
    (h : ∀ (σ : Perm (Fin n)) u, collect w (σ ∘ u) = collect w u) :
    Symmetric (enumerate w) := by
  intro σ
  apply ext_fun
  intro t
  let r := t ∘ σ
  have he : t = r ∘ σ.symm := funext fun i => by simp [r]
  rw [he,reindex_coeff]
  by_cases hs : (∑ i, r i) = Fintype.card V
  · obtain ⟨u,hu⟩ := realize _ hs
    rw [← hu,← freq_relabel,coeff_inventory,coeff_inventory,h]
  · have hs' : (∑ i, (r ∘ σ.symm) i) ≠ Fintype.card V :=
      fun e => hs ((Equiv.sum_comp σ.symm r).symm.trans e)
    rw [outside w _ hs,outside w _ hs']

end Alternant

end Cumulants

end
end CommutingLifts
