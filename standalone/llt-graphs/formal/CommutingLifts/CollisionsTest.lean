module
public import CommutingLifts.CollisionsCoordinate

/-!
# Truncated coefficient spaces recover the pair filtration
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

/-- A coefficient in difference coordinates. -/
def term (p : U → MvPolynomial T K) (m : T →₀ ℕ) (w : U) :=
  (plus K e (p w)).coeff m

theorem term_mem {p : U → MvPolynomial T K}
    (h : p ∈ (atRoot P d (delta K e)).mulVecLin.range) (m : T →₀ ℕ) :
    term e p m ∈ low P d (m e.val.1) := by
  obtain ⟨y,rfl⟩ := h
  let z (i : I) := (plus K e (y i) * X e.val.1 ^ d i).coeff m
  refine ⟨z,?_,?_⟩
  · intro i hi
    unfold z
    rw [X_pow_eq_monomial,coeff_mul_monomial',
      ite_eq_right (fun h => hi.not_ge (Finsupp.single_le_iff.mp h))]
  · funext w
    simp only [term,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,atRoot,of_apply,map_sum,coeff_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_mul,map_pow,plus_delta,
      show plus K e (MvPolynomial.C (P w i)) = MvPolynomial.C (P w i) from
        (plus K e).commutes _,mul_comm (X e.val.1 ^ _),mul_assoc,
      mul_comm (X e.val.1 ^ _),coeff_C_mul]

theorem test_root (n : ℕ) (v : U → K) :
    lift (delta K e) n v ∈ (atRoot P d (delta K e)).mulVecLin.range ↔ v ∈ low P d n := by
  refine ⟨fun h => ?_,extend P d _⟩
  have h' := term_mem P d e h (Finsupp.single e.val.1 n)
  rw [Finsupp.single_eq_same] at h'
  convert h' using 1
  funext w
  simp only [term,lift,map_mul,map_pow,plus_delta,
    show plus K e (MvPolynomial.C (v w)) = MvPolynomial.C (v w) from
      (plus K e).commutes _,mul_comm _ (MvPolynomial.C _),coeff_C_mul,coeff_X_pow,
    ite_true,mul_one]

end Filtered

end Collisions

end
end CommutingLifts
