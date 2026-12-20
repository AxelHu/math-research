import SliceOscillations.Entropy.Coding
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Exponential weights count sparse words without a binomial tail
estimate. The same bound holds for any finite family of admissible words. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Entropy.Weights

open Set Function Filter Topology Metric
open scoped NNReal ENNReal

open Coding

variable {A : Type*} [Fintype A] {n : ℕ}

def score (u : Fin n → Option A) := ∑ i, charge (u i)

def weight (γ : ℝ) (u : Fin n → Option A) := Real.exp (-γ * score u)

theorem total (A : Type*) [Fintype A] (n : ℕ) (γ : ℝ) :
    (∑ u : Fin n → Option A, weight γ u) =
      (1 + (Fintype.card A : ℝ)*Real.exp (-γ))^n := by
  classical
  let f := fun (_ : Fin n) (a : Option A) => Real.exp (-γ * charge a)
  have e (u : Fin n → Option A) : weight γ u = ∏ i, f i (u i) := by
    rw [weight,score,Finset.mul_sum,Real.exp_sum]
  have b (i : Fin n) : (∑ a : Option A, f i a) =
      1 + (Fintype.card A : ℝ)*Real.exp (-γ) := by
    rw [Fintype.sum_option]
    simp [f,charge]
  simp only [e,← Fintype.prod_sum (κ := fun _ : Fin n => Option A) f,b,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem count {γ ρ : ℝ} (p : 0 < γ) (S : Finset (Fin n → Option A))
    (h : ∀ u ∈ S, score u ≤ ρ*n) :
    (S.card:ℝ) ≤ Real.exp ((Fintype.card A * Real.exp (-γ) + γ*ρ) * n) := by
  let b := (Fintype.card A:ℝ) * Real.exp (-γ)
  have l : (S.card:ℝ) * Real.exp (-γ * (ρ*n)) ≤
      ∑ u ∈ S, weight γ u := by
    have q := Finset.sum_le_sum (s := S) (fun i a => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (h i a) (neg_nonpos.mpr p.le)))
    rw [Finset.sum_const,nsmul_eq_mul] at q
    exact q
  have g : (∑ u ∈ S, weight γ u) ≤ (1+b)^n := by
    rw [show (1+b)^n = _ from (total A n γ).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => (Real.exp_pos _).le)
  have u : (1+b)^n ≤ Real.exp (n*b) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by unfold b; positivity)
    rw [add_comm]
    exact Real.add_one_le_exp _
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-γ * (ρ*n)))
  rw [← Real.exp_add]
  refine (l.trans (g.trans u)).trans_eq ?_
  unfold b
  congr 1
  ring

theorem sparse (A : Type*) [Fintype A] {η : ℝ} (t : 0 < η) :
    ∃ ρ > 0, ∀ n : ℕ, ∀ S : Finset (Fin n → Option A),
      (∀ u ∈ S, score u ≤ ρ*n) → (S.card:ℝ) ≤ Real.exp (η*n) := by
  have l := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Fintype.card A : ℝ)
  rw [mul_zero] at l
  obtain ⟨γ,p,b⟩ := ((eventually_gt_atTop 0).and (l.eventually (gt_mem_nhds (half_pos t)))).exists
  let ρ := η / 2 / γ
  refine ⟨ρ,by unfold ρ; positivity,fun n S a => (count p S a).trans ?_⟩
  have e : γ * ρ = η / 2 := mul_div_cancel₀ _ p.ne'
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end SliceOscillations.Entropy.Weights
