module
public import CommutingLifts.ModularDefectMarkings

/-!
# The multivariate descent formula for a standard tableau read in reverse
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv Cumulants Cumulants.Alternant

namespace Tableau

variable {n m : ℕ} {lam : Fin m → ℕ}
    {w u : Fin n → Fin m} {σ : Perm (Fin m)}
    {c : Fin n} {a b : Fin m} {S : Finset (Fin n × Fin n)}


variable {R : Type*} [CommRing R] (z : Fin n × Fin n → R)

theorem collect_terms (lam : Fin m → ℕ) :
    extract lam (collect (marking z)) =
      ∑ S : Finset (Fin n × Fin n), (∑ p ∈ terms lam S, sign p.1) • difference z S := by
  rw [signed_sum]
  simp_rw [terms,sum_filter,Finset.sum_smul]
  rw [sum_comm (s := (univ : Finset (Finset (Fin n × Fin n))))]
  apply sum_congr rfl
  intro p _
  rw [marked_expansion]
  by_cases h : Fits lam p.1 (freq p.2)
  · rw [ite_eq_left h,smul_sum]
    apply sum_congr rfl
    intro S _
    by_cases e : Forced S p.2 <;> simp [e,h]
  · simp [h]

theorem weighted (h : Antitone lam) :
    extract lam (collect (marking z)) =
      ∑ w : Fin n → Fin m with standard lam w, marking z w := by
  rw [collect_terms]
  simp_rw [prescribed h,Finset.sum_smul,one_smul,sum_filter,marked_expansion]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases hw : standard lam w
  · rw [ite_eq_left hw]
    apply sum_congr rfl
    intro S _
    by_cases e : Forced S w <;> simp [e,hw]
  · simp [hw]

theorem bialternant (h : Antitone lam) :
    schurCoeff lam (enumerate (marking z)) =
      ∑ w : Fin n → Fin m with standard lam w, marking z w := by
  rw [coefficient,weighted z h]

end Tableau

end ModularDefect

end
end CommutingLifts
