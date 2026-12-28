module
public import CommutingLifts.CumulantsAlphabet

/-!
# Specialization on arbitrary enumerators, including the empty alphabet
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Finset MvPolynomial
open scoped Classical
variable {n : ℕ} {R : Type*} [CommRing R]

variable {V : Type*} [Fintype V]

theorem freq_cast (u : V → Fin n) :
    expVec (freq (Fin.castSucc ∘ u)) = (expVec (freq u)).mapDomain Fin.castSucc := by
  apply Finsupp.ext
  intro i
  cases i using Fin.lastCases with
  | last =>
    rw [Finsupp.mapDomain_of_notMem_range _ _ last_missing,exponent,freq]
    exact sum_eq_zero fun j _ => ite_eq_right (Fin.castSucc_lt_last _).ne
  | cast i =>
    rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),exponent,exponent,freq,freq]
    simp only [Function.comp_apply,Fin.castSucc_inj]
    apply sum_congr rfl
    intro x _
    by_cases h : u x = i <;> simp [h]

theorem use_last (u : V → Fin (n+1)) (i : V) (hi : u i = Fin.last n) :
    Fin.last n ∈ (expVec (freq u)).support := by
  rw [Finsupp.mem_support_iff,exponent,freq]
  intro hz
  have he := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (mem_univ _)
  simp [hi] at he

/-- Setting the last variable to zero deletes precisely the words using it. -/
theorem trim (w : (V → Fin (n+1)) → R) (v : (V → Fin n) → R)
    (h : ∀ u, w (Fin.castSucc ∘ u) = v u) : dropLast R n (enumerate w) = enumerate v := by
  rw [enumerate,enumerate,map_sum]
  let S := univ.filter (fun u : V → Fin (n+1) => ∀ i, u i ≠ Fin.last n)
  rw [← sum_subset (show S ⊆ univ from subset_univ _) (f := fun u =>
    dropLast R n (monomial (expVec (freq u)) (w u))) (by
      intro u _ hu
      have hn : ¬ ∀ j, u j ≠ Fin.last n := fun ht => hu (mem_filter.mpr ⟨mem_univ _,ht⟩)
      obtain ⟨i,hi⟩ := not_forall.mp hn
      exact killCompl_monomial_eq_zero_of_notMem_range _ _ (use_last u i (not_ne_iff.mp hi))
        last_missing)]
  symm
  refine sum_bij (fun u _ => Fin.castSucc ∘ u) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_univ _,fun j => (Fin.castSucc_lt_last _).ne⟩
  · intro u _ t _ he
    exact funext fun j => Fin.castSucc_injective n (congrFun he j)
  · intro u hu
    have hx (i) : u i ∈ Set.range (@Fin.castSucc n) := by
      rw [Fin.range_castSucc]
      exact lt_of_le_of_ne (Fin.le_last (u i)) ((mem_filter.mp hu).2 i)
    choose z hz using hx
    exact ⟨z,mem_univ _,funext hz⟩
  · intro u _
    rw [freq_cast,h]
    exact (killCompl_monomial_mapDomain _).symm

end Alternant

end Cumulants

end
end CommutingLifts
