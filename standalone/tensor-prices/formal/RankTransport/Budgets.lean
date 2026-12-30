module
public import RankTransport.Layers

/-!
# Testing forward Rényi similarities at order two and infinity
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

/-- z is a lower bound for exp(-D_infty(μ || ν)). -/
def capBudget (μ ν : Ω → ℝ) (z : ℝ) :=
  0 ≤ z ∧ ∀ x, z * μ x ≤ ν x

/-- A density certificate for z ≤ exp(-D₂(μ || ν)). The law μ must be
absolutely continuous, which is automatic at positive similarity. -/
def quadraticBudget (μ ν : Ω → ℝ) (z : ℝ) :=
  0 ≤ z ∧ ∃ d : Ω → ℝ, (∀ x, μ x = ν x * d x) ∧ z * (∑ x, ν x * d x ^ 2) ≤ 1

theorem cap_test {μ ν : Ω → ℝ} {z : ℝ} (hc : capBudget μ ν z)
    (T : Ω → ℝ) (ht : ∀ x, 0 ≤ T x) :
    z * (∑ x, μ x * T x) ≤ ∑ x, ν x * T x := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc.2 x) (ht x)

theorem quadratic_test {μ ν : Ω → ℝ} {z : ℝ} (hc : quadraticBudget μ ν z)
    (hn : ∀ x, 0 ≤ ν x) (T : Ω → ℝ) :
    z * (∑ x, μ x * T x) ^ 2 ≤ ∑ x, ν x * T x ^ 2 := by
  obtain ⟨hz,d,hd,hu⟩ := hc
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => √(ν x) * d x) (fun x => √(ν x) * T x)
  have he (x : Ω) : √(ν x) * d x * (√(ν x) * T x) = μ x * T x := by
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (hn x),hd,mul_assoc]
  simp only [he,mul_pow,fun x => Real.sq_sqrt (hn x)] at h
  refine le_trans (mul_le_mul_of_nonneg_left h hz) ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (sum_nonneg fun x _ => mul_nonneg (hn x) (sq_nonneg _)) hu

theorem cap_quadratic {μ ν : Ω → ℝ} {z : ℝ} (hc : capBudget μ ν z) (hz : 0 < z)
    (hm : ∀ x, 0 ≤ μ x) (ht : ∑ x, μ x = 1) : quadraticBudget μ ν z := by
  let d (x : Ω) := μ x / ν x
  have hn (x) := (mul_nonneg hz.le (hm x)).trans (hc.2 x)
  have he (x) : μ x = ν x * d x := by
    by_cases h : ν x = 0
    · have hv : μ x = 0 := by
        have := hc.2 x
        apply le_antisymm _ (hm x)
        exact nonpos_of_mul_nonpos_right (this.trans_eq h) hz
      simp [hv,h]
    exact (mul_div_cancel₀ _ h).symm
  refine ⟨hz.le,d,he,?_⟩
  rw [← ht,mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases h : ν x = 0
  · simpa only [h, zero_mul, mul_zero] using hm x
  have hd : z * d x ≤ 1 := by
    rw [show d x = μ x / ν x from rfl, ← mul_div_assoc]
    exact (div_le_one (lt_of_le_of_ne (hn x) (Ne.symm h))).mpr (hc.2 x)
  calc
    _ = μ x * (z * d x) := by rw [he x]; ring
    _ ≤ μ x := mul_le_of_le_one_right (hm x) hd

variable {I : Type*} [Fintype I]

lemma tested_mean (μ : Ω → ℝ) (x : Ω → I → Bool) (hn : ∀ z, 0 ≤ μ z)
    (h1 : ∑ z, μ z = 1) (hp : ∀ i, meanBit μ x i ≤ 1 / Fintype.card I) (t : ℝ) :
    t - 1 ≤ ∑ z, μ z * clipped t (x z) := by
  have hs : (∑ z, μ z * ((ones (x z)).card : ℝ)) ≤ 1 := by
    simp only [ones_count,mul_sum]
    rw [sum_comm]
    refine le_trans (sum_le_sum fun i _ => hp i) ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    by_cases h : (Fintype.card I : ℝ) = 0
    · simp [h]
    rw [mul_div_cancel₀ _ h]
  calc
    _ ≤ t - ∑ z, μ z * ((ones (x z)).card : ℝ) := sub_le_sub_left hs t
    _ = ∑ z, μ z * (t - ((ones (x z)).card : ℝ)) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,h1,one_mul]
    _ ≤ _ := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hn z)

end
end PhasePrices.RankTransport
