module
public import RankTransport.Comparison
public import RankTransport.Integral
public import RankTransport.Excess

/-!
# The dimension-free area inequality

This is a statement about the ordinary matrix ranks at the actual
thresholds. Both the rank decomposition and the joint event estimates
are derived from the specified finite probability laws.
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


open MeasureTheory PhasePrices.SquareRepair

namespace Comparison

variable {K Ω R C J : Type*} [Field K] [Fintype K] [Fintype Ω]
  [Fintype R] [Fintype C] [Fintype J] [DecidableEq J]
  {Y : J → Type*} [∀ j, Fintype (Y j)]

variable (L : Comparison K Ω R C Y)

theorem charged_subset (S : Finset R) (hp : ∀ r ∈ S, 0 < L.score r) :
    ∑ r ∈ S, (L.q * L.score r - L.b r) ≤ 1 := by
  rw [sum_sub_distrib, ← mul_sum]
  refine excess L.μ L.ν L.good S L.score L.b L.μ_nn L.μ_total L.ν_nn ?_ ?_
    (fun r hr => (hp r hr).le) (fun r _ => (strength_bound L.matrix L.b L.s r
      L.s_bound).trans (by norm_num))
  · intro r _
    refine le_trans (le_of_eq ?_) (L.error r)
    refine sum_congr rfl fun x _ => ?_
    unfold good; congr 1
  exact fun T hT => L.joint_success T (fun r hr => hp r (hT hr))

theorem total_excess (hq : 0 < L.q) :
    (∑ r, max (L.q * L.score r - L.b r) 0) ≤ 1 := by
  let S := univ.filter (fun r => L.b r < L.q * L.score r)
  have hp (r : R) (hr : r ∈ S) : 0 < L.score r := by
    have he := (L.b_nn r).trans_lt (mem_filter.mp hr).2
    exact pos_of_mul_pos_right he hq.le
  refine le_trans (le_of_eq ?_) (L.charged_subset S hp)
  unfold S
  rw [sum_filter]
  refine sum_congr rfl fun r _ => ?_
  split
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

/-- Sharp universal constant one. The tested law may have arbitrary
dependence and neither input nor output slot dimensions are bounded. -/
theorem critical_area (hq : 0 < L.q) :
    (∫ p : ℝ in Set.Ioc 0 (L.q / 2), (rankAt L.matrix L.b L.s p (p/L.q) : ℝ)) ≤ 1 := by
  rw [integrate_profile _ _ _ _ hq L.b_nn L.s_bound]
  exact L.total_excess hq

/-- A single threshold above the critical overlap has bounded rank. -/
theorem rank_times_gap (p s : ℝ) (hs : 0 < s) :
    (rankAt L.matrix L.b L.s p s : ℝ) * (L.q * s - p) ≤ 1 := by
  rw [rank_profile _ _ _ _ _ hs]
  let S := univ.filter (fun r => L.b r ≤ p ∧ s ≤ L.score r)
  refine le_trans ?_ (L.charged_subset S (fun r hr => hs.trans_le (mem_filter.mp hr).2.2))
  change (S.card : ℝ) * _ ≤ _
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hb, ht⟩ := (mem_filter.mp hr).2
  exact sub_le_sub (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) hb

end Comparison

end
end PhasePrices.RankTransport
