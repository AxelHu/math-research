module
public import CommutingLifts.CollisionsLabelled

/-!
# Transport of polynomial columns through different orders of the label set
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u


open MvPolynomial Filtered
namespace Reindex

variable {K U W T R J : Type*} [Field K] [Fintype U]
    (P : Matrix W U K) (f : T → R)

def pass (v : U → MvPolynomial T K) :=
  P.map MvPolynomial.C *ᵥ (rename f ∘ v)

theorem mapped [Fintype J] (M : Matrix U J (MvPolynomial T K)) (v : J → MvPolynomial T K) :
    pass P f (M *ᵥ v) = (P.map MvPolynomial.C * M.map (rename f)) *ᵥ (rename f ∘ v) := by
  rw [pass,← Matrix.mulVec_mulVec]
  exact congrArg (P.map MvPolynomial.C *ᵥ ·) (funext ((rename f).toRingHom.map_mulVec M v))

theorem by_columns [Fintype J] (M : Matrix U J (MvPolynomial T K))
    (B : Submodule (MvPolynomial R K) (W → MvPolynomial R K))
    (h : ∀ i, pass P f (M.col i) ∈ B) {v} (hv : v ∈ M.mulVecLin.range) : pass P f v ∈ B := by
  obtain ⟨x,rfl⟩ := hv
  change pass P f (M *ᵥ x) ∈ B
  rw [mapped]
  let N := P.map MvPolynomial.C * M.map (rename f)
  have he : N *ᵥ (rename f ∘ x) = ∑ i, rename f (x i) • N.col i := by
    funext a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
      Function.comp_apply,Matrix.col_apply,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => B.smul_mem _ (h i))

theorem lift_map (t : MvPolynomial T K) (n : ℕ) (v : U → K) :
    pass P f (Filtered.lift t n v) = Filtered.lift (rename f t) n (P *ᵥ v) := by
  funext i
  simp only [pass,Filtered.lift,Matrix.mulVec,dotProduct,Matrix.map_apply,Function.comp_apply,
    map_mul,map_sum,Finset.mul_sum,map_pow,rename_C]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem constants (v : U → K) :
    pass P f (MvPolynomial.C ∘ v) = MvPolynomial.C ∘ (P *ᵥ v) := by
  funext i
  simp only [pass,Matrix.mulVec,dotProduct,Matrix.map_apply,Function.comp_apply,
    map_mul,map_sum,rename_C]

end Reindex

end Collisions

end
end CommutingLifts
