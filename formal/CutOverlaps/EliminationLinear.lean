import CutOverlaps.EliminationShear

/-! Linear substitutions cost at most the sum of the
coordinate degree bounds. -/

noncomputable section
open MvPolynomial
namespace CutOverlaps.Elimination

variable {p : Poly} {d : ℕ}

theorem linear (w : Fin 3 → Poly) (first : ∀ i j, degreeOf i (w j) ≤ 1)
    (small : p ∈ box d d 0) : ∀ i, degreeOf i (aeval w p) ≤ 2*d := by
  intro i
  rw [p.as_sum,map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_)
  intro a ha
  have bound := ((mem_restrictSupport_iff ℂ (s := exponents d d 0)).mp small) ha
  have zero := Nat.eq_zero_of_le_zero bound.2.2
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine (degreeOf_mul_le _ _ _).trans ?_
  change degreeOf i (C _) + _ ≤ _
  rw [degreeOf_C,zero_add]
  refine (degreeOf_prod_le _ _ _).trans ?_
  have le (j : Fin 3) : degreeOf i (w j ^ a j) ≤ a j := by
    refine (degreeOf_pow_le _ _ _).trans ?_
    simpa only [mul_one] using Nat.mul_le_mul_left (a j) (first i j)
  refine (Finset.sum_le_sum (fun j _ => le j)).trans ?_
  rw [Fin.sum_univ_three,zero,add_zero,two_mul]
  exact Nat.add_le_add bound.1 bound.2.1

theorem shear_small (small : p ∈ box d d 0) :
    ∀ i, degreeOf i (shear p) ≤ 2*d := by
  refine linear _ ?_ small
  intro i j
  have le (a : Fin 3) : degreeOf i (X a : Poly) ≤ 1 := by
    rw [degreeOf_X]
    split <;> omega
  fin_cases j
  · exact le _
  · exact (degreeOf_sub_le _ _ _).trans (max_le (le _) (le _))
  exact le _

end CutOverlaps.Elimination
