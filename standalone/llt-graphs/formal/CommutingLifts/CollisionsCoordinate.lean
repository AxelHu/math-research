module
public import CommutingLifts.CollisionsLow

/-!
# Expanding at the root hyperplane without localizing any coefficient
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
variable (K : Type*) [CommRing K] (e : Edge T)

/-- Use the first coordinate on an edge as the new difference. -/
def plus : MvPolynomial T K →ₐ[K] MvPolynomial T K :=
  aeval fun i => if i = e.val.1 then X i + X e.val.2 else X i

def minus : MvPolynomial T K →ₐ[K] MvPolynomial T K :=
  aeval fun i => if i = e.val.1 then X i - X e.val.2 else X i

theorem plus_X (i : T) : plus K e (X i) =
    if i = e.val.1 then X i + X e.val.2 else X i := aeval_X _ _

theorem minus_X (i : T) : minus K e (X i) =
    if i = e.val.1 then X i - X e.val.2 else X i := aeval_X _ _

theorem plus_delta : plus K e (delta K e) = X e.val.1 := by
  simp [delta,plus_X,e.property.ne.symm]

theorem back (p : MvPolynomial T K) : minus K e (plus K e p) = p := by
  have h : (minus K e).comp (plus K e) = AlgHom.id _ _ := by
    ext i
    by_cases hi : i = e.val.1 <;> simp [plus_X,minus_X,hi,e.property.ne.symm]
  exact AlgHom.congr_fun h p

theorem back_term (m : T →₀ ℕ) (c : K) :
    minus K e (monomial m c) =
    minus K e (monomial (m - Finsupp.single e.val.1 (m e.val.1)) 1) *
      (delta K e ^ m e.val.1 * MvPolynomial.C c) := by
  have h : Finsupp.single e.val.1 (m e.val.1) ≤ m := Finsupp.single_le_iff.mpr le_rfl
  have he : monomial m c =
      monomial (m - Finsupp.single e.val.1 (m e.val.1)) 1 *
      (X e.val.1 ^ m e.val.1 * MvPolynomial.C c) := by
    rw [← mul_assoc,← monomial_add_single,tsub_add_cancel_of_le h,mul_comm,
      C_mul_monomial,mul_one]
  rw [he,map_mul,map_mul,map_pow,minus_X,ite_eq_left rfl]
  exact congrArg (fun x => _ * (_ * x)) ((minus K e).commutes c)

end Filtered

end Collisions

end
end CommutingLifts
