import TwoStrips.Lifts

/-!
# Exponential decay from triangular pieces of the strips

At the critical value 2 this is the cancellation of S-S², not
a decay statement for the heat semigroup alone.
-/

open Real

namespace TwoStrips
noncomputable section

variable {a n i j : ℕ} {U V : ℤ} {x : ℝ} {X : GridValues}

theorem critical_ratio : (1 : ℝ)/2 ≤ exp (-scale 2 / 3) := by
  rw [← Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1/2)]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
  simp only [scale, if_true]
  linarith [Real.log_two_gt_d9]

theorem ordinary_ratio (ha : 3 ≤ a) :
    2/(a : ℝ) ≤ exp (-scale a / 3) := by
  rw [← Real.log_le_iff_le_exp (by positivity)]
  rw [scale, if_neg (by omega : a ≠ 2)]
  exact log_two_div ha

theorem filtered_decay (ha : 2 ≤ a) (hUV : (a : ℤ)*U = 1+V)
    (hx : Lifts U V x X)
    (hs : InTriangle (Small a X) i j (2*n)) :
    |filtered a X n i j| ≤ exp (-scale a / 3)^n := by
  induction n generalizing i j with
  | zero =>
    rw [filtered, pow_zero]
    exact hs.base.le.trans (div_le_self (by norm_num : (0 : ℝ) ≤ 1) (by linarith))
  | succ n ih =>
    have ha' : 0 < a := by omega
    have h₀ := ih (hs.shift 0 0 (2*n) (by omega))
    have h₁ := ih (hs.shift 0 1 (2*n) (by omega))
    have h₂ := ih (hs.shift 0 2 (2*n) (by omega))
    have he := filtered_heat ha' hUV hx (hs.shift 0 0 (2*n+1) (by omega))
    have he₁ := filtered_heat ha' hUV hx (hs.shift 1 0 (2*n+1) (by omega))
    have he₂ := filtered_heat ha' hUV hx (hs.shift 0 1 (2*n+1) (by omega))
    rw [filtered, pow_succ]
    split
    next h =>
      subst a
      have hc := congrArg abs (critical_step he he₁ he₂)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hc
      have hb := le_trans (abs_sub _ _) (add_le_add h₀ h₂)
      have hlo := mul_le_mul_of_nonneg_left critical_ratio
        (by positivity : 0 ≤ exp (-scale 2 / 3)^n)
      simp only [Nat.add_zero] at hc hb ⊢
      linarith
    next h =>
      have h3 : 3 ≤ a := by omega
      have hc := congrArg abs he
      rw [abs_mul, Nat.abs_cast] at hc
      have hb := le_trans (abs_add_le _ _) (add_le_add h₀ h₁)
      apply le_trans _ (mul_le_mul_of_nonneg_left (ordinary_ratio h3) (by positivity))
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      simp only [Nat.add_zero] at hc hb ⊢
      linarith

theorem filtered_small {w : ℝ} (ha : 2 ≤ a) (hUV : (a : ℤ)*U = 1+V)
    (hx : Lifts U V x X) (hw : 0 < w) (hn : 20*w ≤ (n : ℝ)*scale a)
    (hs : InTriangle (Small a X) i j (2*n)) :
    |filtered a X n i j| ≤ exp (-6*w) := by
  refine (filtered_decay ha hUV hx hs).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  linarith

def GoodStrips (a L m : ℕ) (X : GridValues) : Prop :=
  ∀ i j, ((i ≤ L+4*m ∧ j ≤ 4*m) ∨ (i ≤ 4*m ∧ j ≤ L+4*m)) → Small a X i j

theorem GoodStrips.axis {L m : ℕ} (hg : GoodStrips a L m X)
    (hn : n ≤ m+1) (hm : 0 < m) (hi : i < L) :
    InTriangle (Small a X) i 0 (2*n) ∧ InTriangle (Small a X) 0 i (2*n) := by
  constructor <;> intro u v huv <;> apply hg <;> omega

theorem GoodStrips.heat {L m r : ℕ} (hg : GoodStrips a L m X)
    (ha : 2 ≤ a) (hUV : (a : ℤ)*U = 1+V) (hx : Lifts U V x X)
    (hn : n ≤ m+1) (hr : 2*r ≤ m)
    (hij : i+j+1 < r+r) : Heat a (filtered a X n) i j := by
  apply filtered_heat (by omega) hUV hx
  intro u v huv
  apply hg
  omega

end
end TwoStrips
