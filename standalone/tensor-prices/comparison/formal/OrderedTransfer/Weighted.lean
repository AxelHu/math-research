module

public import OrderedTransfer.Linear

@[expose] public section

/-!
# Weighted powers with possible cancellation

A small one-input value can be caused by nearly exact cancellation
inside a fiber. The compressed mass controls this loss independently
of the comparison with the reference distribution.
-/

noncomputable section
namespace OrderedPhases.Power.Transfer

open Fibers

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem scaled_power {v s w : I → ℝ} {B t C : ℝ}
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hden : 0 < C+t)
    (hle : ∀ i, w i ≤ t) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, 0 < v i) (hs : ∀ i, 0 < s i) (hu : ∀ i, s i ≤ 1)
    (hc : ∀ i, loss (v i) ≤ loss (s i) + C*(1-v i))
    (hm : B ≤ ∏ i, s i) (hB : 0 < B)
    (he : B ≤ Real.exp (-(∑ i, w i * (1-v i)))) :
    B ≤ ∏ i, v i ^ (w i / (C+t)) := by
  have h₁ : ∑ i, w i * loss (v i) ≤
      ∑ i, (t * loss (s i) + C * (w i * (1-v i))) := by
    apply Finset.sum_le_sum
    intro i _
    refine (mul_le_mul_of_nonneg_left (hc i) (hw i)).trans ?_
    rw [mul_add, mul_left_comm _ C]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (hle i) (loss_nonneg (hs i) (hu i))) _
  have h₂ : ∑ i, w i * (1-v i) ≤ loss B := by
    have h := Real.log_le_log hB he
    rw [Real.log_exp] at h
    exact le_neg.mpr h
  have h₃ : ∑ i, loss (s i) ≤ loss B := by
    rw [← loss_prod hs]
    exact neg_le_neg (Real.log_le_log hB hm)
  have h₄ : ∑ i, w i * loss (v i) ≤ (C+t) * loss B := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h₁
    rw [add_mul, add_comm (C * _)]
    exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left h₃ ht)
      (mul_le_mul_of_nonneg_left h₂ hC))
  have h₅ : ∀ i, 0 < v i ^ (w i / (C+t)) := fun i => Real.rpow_pos_of_pos (hv i) _
  rw [← Real.log_le_log_iff hB (Finset.prod_pos (fun i _ => h₅ i)), ← neg_le_neg_iff]
  change loss (∏ i, v i ^ (w i / (C+t))) ≤ loss B
  rw [loss_prod h₅]
  have h₆ (i : I) : loss (v i ^ (w i / (C+t))) = w i * loss (v i) / (C+t) := by
    rw [loss, Real.log_rpow (hv i), loss, mul_neg, div_mul_eq_mul_div, neg_div]
  simp_rw [h₆]
  rw [← Finset.sum_div, div_le_iff₀' hden]
  exact h₄

variable {X J D : Type} [Fintype X] [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  (L : J → X → D) (ν : Law X) (q : I → X → Circle)
  (μ : I → Law X) (a b : I → ℝ) {θ : ℝ}

def costFactor := slope (Real.sqrt (Fibers.count L))

omit [DecidableEq J] [Fintype D] in
theorem costFactor_nonneg : 0 ≤ costFactor L := slope_nonneg _

theorem weighted (ht : 0 < θ) (hu : θ ≤ 1) (href : OnLaw L ν θ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h₁ : ∀ i x, a i * ν.mass x ≤ (μ i).mass x)
    (h₂ : ∀ i x, b i * (μ i).mass x ≤ ν.mass x)
    {r : ℝ} (hr : 0 < r) (hw : ∀ i, a i * b i ≤ r) :
    joint L μ q ≤ ∏ i, value L (μ i) (q i) ^
      ((θ * (a i*b i)) / (costFactor L + θ*r)) := by
  by_cases hz : 0 < joint L μ q
  · have hs := joint_upper L μ q
    have hp := coordinate_pos (fun i => nonneg L (μ i) (q i)) (hz.trans_le hs)
    have hv (i : I) : 0 < value L (μ i) (q i) := by
      refine lt_of_le_of_ne (value_nonneg _ _ _) (fun e => ?_)
      exact (hp i).ne' ((mass_zero L _ _).mpr e.symm)
    apply scaled_power (mul_pos ht hr).le (costFactor_nonneg L)
      (add_pos_of_nonneg_of_pos (costFactor_nonneg L) (mul_pos ht hr))
      (fun i => mul_le_mul_of_nonneg_left (hw i) ht.le)
      (fun i => mul_nonneg ht.le (mul_nonneg (ha i) (hb i)))
      hv hp (fun _ => le_one _ _ _)
      (fun i => Fibers.comparison (hv i) (value_le_mass _ _ _) (le_one _ _ _)
        (count_bound _ _ _)) hs hz
    simpa only [Finset.mul_sum, mul_assoc] using
      varying_exp L ν q μ a b ht.le hu href ha hb h₁ h₂
  exact (le_of_not_gt hz).trans
    (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (value_nonneg _ _ _) _))

end OrderedPhases.Power.Transfer
