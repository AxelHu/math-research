module

public import NormWires.Budget

@[expose] public section

/-!
# Parity coefficients for the sharp example

Give the label on S the signed multiplicity (−1)^|S| times the number
of probes in its row. The weight contained in B is zero for B empty,
one for B full, and 1 + (−1)^|B| otherwise. Each probe therefore sees
a total weight of absolute value at most one.
-/

noncomputable section

namespace NormWires.Sharp

open Finset

variable {I : Type*} [DecidableEq I] [Fintype I]

def coeff (S : Finset I) : ℝ := (-1 : ℝ)^S.card * ((probes S).card : ℝ)

omit [Fintype I] in
theorem parity_sum (U : Finset I) (x : ℝ) :
    (∑ S ∈ U.powerset, x^S.card) = (x+1)^U.card := by
  have he := prod_add (fun _ => x) (fun _ => 1) U
  simpa [prod_const] using he.symm

theorem parity_cost (hm : 2 ≤ Fintype.card I) (S : Finset I) :
    (if 2 ≤ S.card then coeff S else 0) =
      (-2 : ℝ)^S.card - (-1 : ℝ)^S.card * 2 + (if S = ∅ then 1 else 0)
        - (if S = univ then (-1 : ℝ)^S.card else 0) := by
  have he : (if 2 ≤ S.card then coeff S else 0) =
      (-1 : ℝ)^S.card * (if 2 ≤ S.card then ((probes S).card : ℝ) else 0) := by
    unfold coeff
    split <;> simp
  have hc : (-1 : ℝ)^S.card * (if S = ∅ then 1 else 0) = if S = ∅ then 1 else 0 := by
    split
    · rename_i hz
      simp [hz]
    simp
  rw [he,cost_formula hm,mul_sub,mul_add,mul_sub,hc,← mul_pow]
  simp only [neg_mul,one_mul,mul_ite,mul_one,mul_zero]

theorem parity_prefix (hm : 2 ≤ Fintype.card I) (U : Finset I) :
    (∑ S ∈ U.powerset with 2 ≤ S.card, coeff S) =
      (-1 : ℝ)^U.card - 0^U.card * 2 + 1 -
        (if U = univ then (-1 : ℝ)^(Fintype.card I) else 0) := by
  rw [sum_filter]
  simp only [parity_cost hm,sum_sub_distrib,sum_add_distrib,← sum_mul,
    parity_sum,sum_ite_eq',mem_powerset,empty_subset,ite_true,
    univ_subset_iff,card_univ]
  norm_num

theorem parity_total (hm : 2 ≤ Fintype.card I) :
    ∑ S ∈ supports I, coeff S = 1 := by
  have hn : Fintype.card I ≠ 0 := by omega
  rw [supports,parity_prefix hm,ite_eq_left rfl,card_univ,zero_pow hn]
  ring

theorem parity_response (hm : 2 ≤ Fintype.card I) (B : Finset I) :
    |∑ S ∈ supports I, coeff S * response B S| ≤ 1 := by
  have he (S : Finset I) :
      coeff S * response B S = coeff S - (if S ⊆ B then coeff S else 0) := by
    unfold response
    split <;> simp
  have hsub : (supports I).filter (fun S => S ⊆ B) =
      B.powerset.filter (fun S => 2 ≤ S.card) := by
    ext S
    simp [mem_supports,and_comm]
  simp only [he,sum_sub_distrib,parity_total hm]
  rw [← sum_filter,hsub,parity_prefix hm]
  by_cases hf : B = univ
  · rw [hf,ite_eq_left rfl,card_univ,zero_pow (by omega)]
    norm_num
  rw [ite_eq_right hf]
  by_cases hz : B.card = 0
  · norm_num [hz]
  rw [zero_pow hz,zero_mul,sub_zero,sub_zero,sub_add_cancel_right,abs_neg,
    abs_pow,abs_neg,abs_one,one_pow]

end NormWires.Sharp
