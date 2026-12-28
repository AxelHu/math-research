module
public import CommutingLifts.CumulantsEnumerate

/-!
# Multiplicative generating functions on arbitrary disjoint unions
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

variable {J : Type*} [Fintype J] {B : J → Type*} [∀ j, Fintype (B j)]

theorem as_powers (u : V → Fin n) (c : R) :
    monomial (expVec (freq u)) c = C c * ∏ v, X (u v) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [exponent,freq,← Finset.prod_pow_eq_pow_sum]
  rw [prod_comm]
  congr 1
  apply prod_congr rfl
  intro v _
  rw [prod_eq_single_of_mem (u v) (mem_univ _)]
  · simp
  · intro j _ h
    simp [Ne.symm h]

def splitWords (e : ((j : J) × B j) ≃ V) (n : ℕ) :
    (V → Fin n) ≃ ((j : J) → B j → Fin n) :=
  (Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Equiv.piCurry (fun _ _ => Fin n))

/-- Products of actual generating polynomials, including empty blocks,
are sums over one filling of the disjoint union. -/
theorem product (e : ((j : J) × B j) ≃ V) (w : (j : J) → (B j → Fin n) → R) :
    (∏ j, enumerate (w j)) =
      enumerate (fun u : V → Fin n => ∏ j, w j (fun b => u (e ⟨j,b⟩))) := by
  unfold enumerate
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv (splitWords e n) _ _ fun u => ?_
  simp only [as_powers,prod_mul_distrib,map_prod]
  have he : ∏ v, (X (u v) : MvPolynomial (Fin n) R) =
      ∏ j : J, ∏ b : B j, X (u (e ⟨j,b⟩)) := by
    rw [← Equiv.prod_comp e (fun v => (X (u v) : MvPolynomial (Fin n) R)),
      Fintype.prod_sigma]
  rw [he]
  rfl

theorem map_collect (w : (V → Fin n) → R) {S : Type*} [CommRing S] (g : R →+ S)
    (u : V → Fin n) : g (collect w u) = collect (fun v => g (w v)) u := by
  rw [collect,map_sum]
  rfl

theorem sum_word {J : Type*} [Fintype J] (w : J → (V → Fin n) → R)
    (m : J → ℤ) :
    (∑ j, m j • enumerate (w j)) = enumerate (fun u => ∑ j, m j • w j u) := by
  simp only [enumerate,smul_sum,smul_monomial,map_sum]
  rw [sum_comm]

end Alternant

end Cumulants

end
end CommutingLifts
