import ConditionalPowers.WindowIteration
import ConditionalPowers.Windows
import Mathlib.Tactic
noncomputable section
open Finset
namespace ConditionalPowers.WindowBudget
open WindowIteration

def exponent (b d : ℕ) (α γ : ℝ) (L : ℕ) : ℝ :=
  (b:ℝ) + (∑ i ∈ range L, (2:ℝ)^i*((d:ℝ)+α)) - (2:ℝ)^L*((d:ℝ)+γ)

theorem negative_window (b d : ℕ) (α γ : ℝ) (h : α < γ) :
    ∃ L : ℕ, 0<L ∧ exponent b d α γ L < 0 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (((b:ℝ)-(d:ℝ)-α)/(γ-α)) (by norm_num : (1:ℝ)<2)
  have hh := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  have H := ConditionalPowers.window_exponent (b:ℝ) ((b:ℝ)-(d:ℝ)) α γ (n+1)
  rw [show (b:ℝ)-((b:ℝ)-(d:ℝ))=(d:ℝ) by ring] at H
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  unfold exponent
  rw [H,pow_succ]
  nlinarith [mul_nonneg (show (0:ℝ)≤2^n by positivity) (sub_nonneg.mpr h.le)]

theorem scale_pow (M : ℝ) (hM : 0 < M) (i : ℕ) (s : ℝ) :
    (scale M i)^s = M^((2:ℝ)^i*s) := by
  unfold scale
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Real.rpow_natCast_mul hM.le (2^i) s).symm

theorem product (M : ℝ) (hM : 0 < M) (G t : ℝ) (L : ℕ) :
    (∏ i ∈ range L, (G*(scale M i)^t)) = G^L * M^(∑ i ∈ range L, (2:ℝ)^i*t) := by
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,scale_pow M hM,
    Real.rpow_sum_of_pos hM]

theorem cost (M : ℝ) (hM : 0 < M) (A D G α γ : ℝ) (b d L : ℕ) :
    ((A*M^b)*(∏ i ∈ range L, (G*(scale M i)^((d:ℝ)+α)))) *
      (D*((scale M L)⁻¹)^((d:ℝ)+γ)) =
    (A*G^L*D)*M^(exponent b d α γ L) := by
  have hp : 0 ≤ scale M L := pow_nonneg hM.le _
  rw [product M hM,Real.inv_rpow hp,scale_pow M hM,← Real.rpow_neg hM.le]
  unfold exponent
  rw [sub_eq_add_neg,Real.rpow_add hM,Real.rpow_add hM, Real.rpow_natCast]
  ring
end ConditionalPowers.WindowBudget
