module
public import CommutingLifts.BicumulantsWitness

/-!
# Factoring at the rank and lifting a full complementary-degree minor
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Matrix
namespace Square
variable {K I J N : Type*} [Field K] [Fintype I] [Fintype J] [Fintype N]

omit [Fintype J] in
theorem factor (A : Matrix I J K) :
    ∃ (L : Matrix I (Fin A.rank) K) (R : Matrix (Fin A.rank) J K), L * R = A := by
  rw [← Matrix.finrank_span_range_col]
  obtain ⟨f,_,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
  have aux (j) : ∃ c : Fin (finrank K (Submodule.span K (Set.range A.col))) → K, ∑ i, c i • f i = A.col j := by
    apply (Submodule.mem_span_range_iff_exists_fun K).mp
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self j)
  choose c hc using aux
  refine ⟨.of fun i k => f k i,.of fun k j => c j k,?_⟩
  ext i j
  have he := congrFun (hc j) i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  rw [Matrix.mul_apply]
  exact Eq.trans (sum_congr rfl (fun _ _ => mul_comm _ _)) he

theorem initial (A B : Matrix I I K) (x y : I → ℕ) (d : ℕ)
    (ha : A.det ≠ 0)
    (hz : ∀ i j, x i + y j ≠ d → A i j = 0)
    (hl : ∀ i j, x i + y j ≤ d → B i j = A i j) : B.det = A.det := by
  obtain ⟨τ,hτ⟩ : ∃ τ : Equiv.Perm I, ∀ i, x (τ i) + y i = d := by
    by_contra! hn
    apply ha
    rw [det_apply']
    refine sum_eq_zero fun τ _ => ?_
    obtain ⟨i,hi⟩ := hn τ
    rw [prod_eq_zero (f := fun j => A (τ j) j) (mem_univ i) (hz _ _ hi),mul_zero]
  rw [det_apply',det_apply']
  apply sum_congr rfl
  intro σ _
  have hs : (∑ i, (x (σ i) + y i)) = ∑ _i : I, d := by
    rw [← sum_congr (s₁ := univ) rfl (fun i _ => hτ i),sum_add_distrib,
      sum_add_distrib,Equiv.sum_comp σ x,Equiv.sum_comp τ x]
  by_cases hh : ∀ i, x (σ i) + y i ≤ d
  · exact congrArg (_ * ·) (prod_congr rfl (fun i _ => hl _ _ (hh i)))
  · have hs' : ∃ i, x (σ i) + y i < d := by
      by_contra! hn
      have he := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => hn i)).mp hs.symm
      exact hh (fun i => (he i (mem_univ _)).ge)
    obtain ⟨i,hi⟩ := hs'
    have h0 := hz _ _ hi.ne
    rw [prod_eq_zero (f := fun j => A (σ j) j) (mem_univ i) h0,
      prod_eq_zero (f := fun j => B (σ j) j) (mem_univ i) ((hl _ _ hi.le).trans h0)]

end Square

end Bicumulants

end
end CommutingLifts
