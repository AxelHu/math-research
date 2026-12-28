module
public import CommutingLifts.CollisionsTest

/-!
# All coefficients in difference coordinates characterize the root module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions MvPolynomial Matrix
open scoped Classical
namespace Filtered

variable {K T I J U W : Type*} [CommRing K] [LinearOrder T]
    [Fintype I] (P : Matrix U I K) (d : I → ℕ)


open Bridge
variable (e : Edge T)

theorem total_expansion [Fintype U] (p : U → MvPolynomial T K) :
    ∃ S : Finset (T →₀ ℕ),
      p = ∑ m ∈ S, (minus K e (monomial (m - Finsupp.single e.val.1 (m e.val.1)) 1)) •
        lift (delta K e) (m e.val.1) (term e p m) := by
  let S := Finset.univ.biUnion fun w => (plus K e (p w)).support
  refine ⟨S,?_⟩
  funext w
  have hs : (plus K e (p w)).support ⊆ S :=
    fun _ h => Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,h⟩
  have ht : plus K e (p w) = ∑ m ∈ S, monomial m ((plus K e (p w)).coeff m) := by
    refine (as_sum _).trans (Finset.sum_subset hs ?_)
    intro m _ h
    rw [notMem_support_iff.mp h,map_zero]
  rw [Finset.sum_apply]
  refine (back K e (p w)).symm.trans ?_
  rw [ht,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  exact back_term K e m _

/-- A constraint in every coefficient of the remaining variables,
with the flag indexed just by the exponent of the difference. -/
theorem all_terms [Fintype U] (p : U → MvPolynomial T K) :
    p ∈ (atRoot P d (delta K e)).mulVecLin.range ↔
      ∀ m, term e p m ∈ low P d (m e.val.1) := by
  refine ⟨term_mem P d e,fun h => ?_⟩
  obtain ⟨S,hS⟩ := total_expansion e p
  refine hS.symm ▸ ?_
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (extend P d _ (h i))

end Filtered

end Collisions

end
end CommutingLifts
