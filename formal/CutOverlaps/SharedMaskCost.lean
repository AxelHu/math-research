import CutOverlaps.SharedReading

noncomputable section

/-! A reference probability for each flag bounds the
joint entropy of the entire expensive mask. There is
no independence requirement on these flags. -/

open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Dictionary.Shared
open Cells

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]

theorem binary (A : Set Ω) :
    entropy P univ (Narrow.test A) (blank _) =
      P.real A*bits (P.real A) + P.real Aᶜ*bits (P.real Aᶜ) := by
  have yes (x) (_ : x ∈ univ) (h : x ∈ A) :
      score P univ (Narrow.test A) (blank _) x = bits (P.real A) := by
    simp only [score,pointCost,pair_unit,blank_at,univ_inter,Narrow.test,flag,if_pos h,
      probReal_univ,show bits 1 = 0 by simp [bits],sub_zero]
  have no (x) (_ : x ∈ univ) (h : x ∉ A) :
      score P univ (Narrow.test A) (blank _) x = bits (P.real Aᶜ) := by
    simp only [score,pointCost,pair_unit,blank_at,univ_inter,Narrow.test,flag,if_neg h,
      probReal_univ,show bits 1 = 0 by simp [bits],sub_zero]
  rw [entropy,Odds.two_pieces P _ A yes no,univ_inter,univ_inter]

theorem priced (A : Set Ω) {δ : ℝ} (pos : 0 < δ) (small : δ < 1) :
    entropy P univ (Narrow.test A) (blank _) ≤
      bits (1-δ) + bits δ * P.real A := by
  have total := Odds.totals P Set.univ A
  rw [probReal_univ,univ_inter,univ_inter] at total
  have a : P.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have b : P.real Aᶜ ≤ 1 := (measureReal_mono (subset_univ Aᶜ)).trans_eq probReal_univ
  have yes := gibbs_atom measureReal_nonneg a pos.le (fun _ => pos)
  have no := gibbs_atom measureReal_nonneg b (sub_pos.mpr small).le (fun _ => sub_pos.mpr small)
  have free := bits_nonneg (sub_pos.mpr small).le (sub_le_self _ pos.le)
  rw [binary]
  have e : ((1:ℝ)*δ-P.real A) / Real.log 2 +
      (1*(1-δ)-P.real Aᶜ) / Real.log 2 = 0 := by
    rw [←add_div]
    have num : (1:ℝ)*δ-P.real A + (1*(1-δ)-P.real Aᶜ) = 0 := by linarith only [total]
    rw [num,zero_div]
  rw [show bits 1 = 0 by simp [bits]] at yes no
  linarith only [yes,no,e,mul_le_of_le_one_left free b]

theorem flags (E : Ω → Finset ℕ) (n : ℕ) (sub : ∀ x, E x ⊆ Finset.range n) :
    price P E ≤ ∑ k ∈ Finset.range n,
      entropy P univ (Narrow.test {x | k ∈ E x}) (blank _) := by
  refine sum P _ _ _ _ ?_
  intro x y hy
  change E y = E x
  ext k
  by_cases hk : k ∈ Finset.range n
  · have h := hy k hk
    by_cases h1 : k ∈ E x
    · simpa only [Narrow.test,flag,mem_setOf_eq,h1,if_true,iff_true] using h
    simpa only [Narrow.test,flag,mem_setOf_eq,mem_compl_iff,h1,if_false,iff_false] using h
  exact iff_of_false (fun h => hk (sub y h)) (fun h => hk (sub x h))

theorem count (E : Ω → Finset ℕ) (n : ℕ) (sub : ∀ x, E x ⊆ Finset.range n) :
    ∑ k ∈ Finset.range n, P.real {x | k ∈ E x} = ∫ x, ((E x).card:ℝ) ∂P := by
  have eq (k : ℕ) :
      P.real {x | k ∈ E x} = ∫ x, ({x | k ∈ E x}).indicator (fun _ => (1:ℝ)) x ∂P := by
    rw [integral_indicator (Set.toFinite _).measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  simp_rw [eq]
  rw [←integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have same : (Finset.range n).filter (fun k => k ∈ E x) = E x := by
    ext k
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun h => sub x h)
  simp only [Set.indicator,mem_setOf_eq,←Finset.sum_filter,same,Finset.sum_const,
    nsmul_eq_mul,mul_one]

theorem sparse_price (E : Ω → Finset ℕ) (n : ℕ) (sub : ∀ x, E x ⊆ Finset.range n)
    {δ : ℝ} (pos : 0 < δ) (small : δ < 1) :
    price P E ≤ (n:ℝ)*bits (1-δ) + bits δ * ∫ x, ((E x).card:ℝ) ∂P := by
  refine (flags P E n sub).trans ((Finset.sum_le_sum fun k _ =>
    priced P {x | k ∈ E x} pos small).trans_eq ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ←Finset.mul_sum,count P E n sub]

end CutOverlaps.Dictionary.Shared
