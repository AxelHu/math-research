module
public import CommutingLifts.CumulantsConnectedCounts

/-!
# The connected-spanning-subgraph polynomial in the normalization q minus one
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Multigraph
open Restrictions ChainWeight Finset Polynomial
open scoped Classical
attribute [local instance] ChainWeight.partType

variable {E : Type*} {s : ℕ} (x y : E → Clr s) (J : Finset E)

variable [Fintype E]

def Spanning : ℤ[X] := ∑ J : Finset E with Connected x y J, (X-1)^(J.card-s)

def internal (π : Part s) := ∑ j, if π (x j) (y j) then 1 else 0

theorem binomial (π : Part s) :
    (X : ℤ[X])^(internal x y π) =
      ∑ J : Finset E with Inside x y J π, (X-1)^J.card := by
  let S := Finset.univ.filter (fun e => π (x e) (y e))
  have he : internal x y π = S.card := by
    rw [internal,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  have hs : univ.filter (fun J : Finset E => Inside x y J π) = S.powerset := by
    ext J
    rw [mem_filter,mem_powerset]
    simp [Finset.subset_iff,S,Inside]
  rw [hs,he,← prod_const (s := S)]
  have hd : (X : ℤ[X]) = X-1+1 := (sub_add_cancel _ _).symm
  conv => lhs; arg 2; ext e; rw [hd]
  rw [prod_add_one]
  exact sum_congr rfl fun _ _ => prod_const _

theorem connected_expansion :
    (X-1)^s * Spanning x y = ∑ π : Part s, Series.mu π • (X : ℤ[X])^(internal x y π) := by
  have first : (X-1)^s * Spanning x y =
      ∑ J : Finset E with Connected x y J, (X-1)^J.card := by
    rw [Spanning,mul_sum]
    refine sum_congr rfl fun J h => ?_
    rw [← pow_add,add_tsub_cancel_of_le (edge_lower x y J (mem_filter.mp h).2)]
  rw [first,sum_filter]
  simp_rw [binomial,Finset.sum_filter,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro J _
  simp only [smul_ite,smul_zero,← Finset.sum_filter,← Finset.sum_smul]
  rw [signed_sum]
  split <;> simp

theorem disconnected (h : ¬ Connected x y univ) : Spanning x y = 0 := by
  apply sum_eq_zero
  intro J hj
  exfalso
  have he := (components_le x y J (components x y univ)).mpr
    (fun e _ => (components_le x y univ _).mp le_rfl e (mem_univ _))
  rw [show components x y J = ⊤ from (mem_filter.mp hj).2] at he
  exact h (top_le_iff.mp he)

theorem at_one : (Spanning x y).eval 1 =
    ((univ.filter (fun J : Finset E => Connected x y J ∧ J.card = s)).card : ℤ) := by
  rw [Spanning,eval_finsetSum]
  have he (J : Finset E) (hJ : Connected x y J) :
      Polynomial.eval 1 ((X-1)^(J.card-s) : ℤ[X]) = if J.card = s then 1 else 0 := by
    have := edge_lower x y J hJ
    by_cases hz : J.card = s
    · simp [hz]
    · simp [hz,zero_pow (by omega : J.card-s ≠ 0)]
  refine Eq.trans (sum_congr rfl (fun J h => he J (mem_filter.mp h).2)) ?_
  rw [← sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_one]

end Multigraph

end Cumulants

end
end CommutingLifts
