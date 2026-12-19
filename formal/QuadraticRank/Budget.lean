import QuadraticRank.Source
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! A genuine budget computation with thirteen coordinates.
The first ten dimensions are 19/100 and the last three are 4/5. -/
noncomputable section
namespace QuadraticRank.Example
open Finset Source

def cheap : Finset (Fin 13) := univ.filter fun i => i.val < 10
def prefixSet (j : ℕ) : Finset (Fin 13) := univ.filter fun i => i.val < j

def weight (i : Fin 13) : ℝ :=
  (80 - if i ∈ cheap then 61 else 0) / 100

theorem weight_mem (i : Fin 13) :
    weight i = if i.val < 10 then 19/100 else 4/5 := by
  by_cases h : i.val < 10 <;> norm_num [weight,cheap,h]

theorem total (T : Finset (Fin 13)) :
    100 * (∑ i ∈ T, weight i) =
      80 * (T.card : ℝ) - 61 * ((T.filter (· ∈ cheap)).card : ℝ) := by
  calc
    _ = ∑ i ∈ T, (80 - if i ∈ cheap then (61:ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold weight
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, sum_const, sum_const]
      simp only [nsmul_eq_mul]
      ring

theorem feasible_iff (T : Finset (Fin 13)) (c : ℤ) :
    (∑ i ∈ T, weight i) ≤ (c : ℝ) ↔
      80 * (T.card : ℤ) - 61 * ((T.filter (· ∈ cheap)).card : ℤ) ≤ 100*c := by
  rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < 100 by norm_num),total]
  norm_cast

theorem mass : (↑(4:ℤ) : ℝ) < ∑ i, weight i := by
  have h := total univ
  have hc : (univ.filter (· ∈ cheap)).card = 10 := by decide +kernel
  rw [hc,card_univ,Fintype.card_fin] at h
  norm_num at h ⊢
  linarith only [h]

theorem small (i : Fin 13) : weight i ≤ 1 := by
  rw [weight_mem]
  split <;> norm_num

def data := profile weight (k := 4) (by decide) mass small

def counts (c : ℤ) : ℤ := if c = 1 then 5 else c+8

theorem lower {c : ℤ} (hc : 1 ≤ c) (hk : c ≤ 4) :
    counts c ≤ capacity weight c := by
  let S := prefixSet (counts c).toNat
  have size : (S.card : ℤ) = counts c := by
    dsimp only [S]
    interval_cases c <;> decide +kernel
  have valid : (∑ i ∈ S, weight i) ≤ (c:ℝ) := by
    rw [feasible_iff]
    dsimp only [S]
    interval_cases c <;> decide +kernel
  exact size.symm.le.trans (capacity_upper weight S valid)

theorem actual_counts {c : ℤ} (hc : 1 ≤ c) (hk : c ≤ 4) :
    data.j c = counts c := by
  change capacity weight c = _
  refine le_antisymm ?_ (lower hc hk)
  let T := best weight c
  have bound := (feasible_iff T c).mp (feasible weight (by omega))
  have h₁ : (T.filter (· ∈ cheap)).card ≤ T.card := card_filter_le _ _
  have h₂ : (T.filter (· ∈ cheap)).card ≤ cheap.card :=
    card_le_card fun _ h => (mem_filter.mp h).2
  have h₃ : cheap.card = 10 := by decide +kernel
  change (T.card : ℤ) ≤ _
  unfold counts
  split <;> omega

end QuadraticRank.Example
