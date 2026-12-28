module
public import CommutingLifts.CollisionsLow

/-!
# Ranks of degree filtrations and independence of external products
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


theorem linear_combination (x : I → K) : P *ᵥ x = ∑ i, x i • P.col i := by
  funext w
  simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem low_le (n : ℕ) (S : Submodule K (U → K)) :
    low P d n ≤ S ↔ ∀ i, d i ≤ n → P.col i ∈ S := by
  refine ⟨fun h i hi => h (low_mono _ _ hi (low_col _ _ _)),?_⟩
  rintro h _ ⟨x,hx,rfl⟩
  rw [linear_combination]
  apply S.sum_mem
  intro i _
  rcases le_or_gt (d i) n with hi|hi
  · exact S.smul_mem _ (h i hi)
  · rw [hx i hi,zero_smul]
    exact S.zero_mem

theorem low_span (n : ℕ) : low P d n =
    Submodule.span K (Set.range (fun i : {i // d i ≤ n} => P.col i.val)) := by
  apply le_antisymm
  · rw [low_le]
    exact fun i hi => Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact low_mono _ _ i.property (low_col _ _ _)

theorem low_rank [StrongRankCondition K] (h : Function.Injective P.mulVec) (n : ℕ) :
    Module.finrank K (low P d n) = Fintype.card {i // d i ≤ n} := by
  rw [low_span]
  exact finrank_span_eq_card ((Matrix.mulVec_injective_iff.mp h).comp
    (Subtype.val : {i // d i ≤ n} → I) Subtype.val_injective)

theorem low_range (n : ℕ) : low P d n ≤ P.mulVecLin.range :=
  fun _ ⟨x,_,hx⟩ => ⟨x,hx⟩

theorem full (n : ℕ) (h : ∀ i, d i ≤ n) : low P d n = P.mulVecLin.range := by
  apply le_antisymm (low_range _ _ _)
  rintro _ ⟨x,rfl⟩
  exact ⟨x,fun i hi => (hi.not_ge (h i)).elim,rfl⟩

theorem product_injective [Fintype J] (Q : Matrix W J K)
    (hp : Function.Injective P.mulVec) (hq : Function.Injective Q.mulVec) :
    Function.Injective (Matrix.of (fun z : U × W => fun i : I × J =>
      P z.1 i.1 * Q z.2 i.2)).mulVec := by
  intro x y h
  have he (u : U) (w : W) (v : I × J → K) :
      (Matrix.of (fun z : U × W => fun i : I × J => P z.1 i.1 * Q z.2 i.2) *ᵥ v) (u,w) =
      (P *ᵥ fun i => (Q *ᵥ fun j => v (i,j)) w) u := by
    rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
    simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum,mul_assoc]
  have hv (w : W) : (fun i => (Q *ᵥ fun j => x (i,j)) w) =
      (fun i => (Q *ᵥ fun j => y (i,j)) w) := by
    apply hp
    funext u
    rw [← he,← he,h]
  exact funext fun i => congrFun (hq (funext fun w => congrFun (hv w) i.1)) i.2

end Filtered

end Collisions

end
end CommutingLifts
