module
public import CommutingLifts.CollisionsRectWrite

/-!
# The actual weight-preserving tableau correspondence in every finite alphabet
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


variable (w : Cell b c → Fin n)

theorem area_cut (k : Fin (n+1)) :
    area (rows w k) = ∑ z : Cell b c, if (w z).val < k.val then 1 else 0 := by
  rw [Fintype.sum_prod_type,area]
  apply sum_congr rfl
  intro i _
  rw [sum_boole,Nat.cast_id]
  rfl

theorem multiplicities (k : Fin n) :
    area (rows w k.succ) - area (rows w k.castSucc) = freq w k := by
  suffices he : area (rows w k.succ) = freq w k + area (rows w k.castSucc) by
    rw [he,Nat.add_sub_cancel]
  rw [area_cut,area_cut,freq,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  simp only [Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> omega

theorem trace_weight (w : Tableau b c n) :
    emission (X (R := ℤ)) (trace w) =
      MvPolynomial.monomial (expVec (freq w.val)) 1 := by
  simp only [emission,trace,multiplicities,prod_powers]

/-- The polynomial counts actual semistandard rectangle words. -/
theorem enumerate_legal (b c n : ℕ) :
    poly b c n = enumerate (fun w : Cell b c → Fin n => if Legal w then 1 else 0) := by
  rw [poly,walk_sum,← Equiv.sum_comp (correspondence b c n) (emission X),enumerate]
  have he (v : Cell b c → Fin n) :
      MvPolynomial.monomial (expVec (freq v)) (if Legal v then (1 : ℤ) else 0) =
        if Legal v then MvPolynomial.monomial (expVec (freq v)) 1 else 0 := by
    split <;> simp
  simp_rw [he]
  rw [← sum_filter,Alternant.univ_eq _ (inferInstance : Fintype (Cell b c → Fin n)),
    sum_subtype _ (fun v => mem_filter.trans (and_iff_right (mem_univ v)))]
  exact sum_congr rfl fun v _ => trace_weight v

end Rect

end Collisions

end
end CommutingLifts
