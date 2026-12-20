import AnalyticOverlaps.FieldChoice
import Mathlib.Data.Nat.Log

/-!
# Conversion of a linear zero budget into a logarithmic word length

One more than the binary logarithm of the budget is enough. The same
budget can cover both the list size and the coefficient in the
logarithmic derivative estimate, by enlarging the exponential base q.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

/-- The quantitative input from the zero-list argument. -/
structure Budget (P Q W : ℂ → ℂ) (Ω J : Set ℂ) (d q : ℝ) (n : ℕ) : Prop where
  real : RealOn Ω W
  analytic : AnalyticOnNhd ℂ W Ω
  small : ∀ x ∈ J, ‖W x‖ ≤ q ^ n
  comparison : ∀ z ∈ Ω, P (z + W z) = Q z
  zeros : ∃ Z : Finset ℂ, Z.card ≤ n ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ d → ∀ z ∈ Ω, (∀ r ∈ Z, ε ≤ dist z r) →
      W z ≠ 0 ∧ ‖deriv W z‖ ≤ (n / ε) * ‖W z‖

def depth (n : ℕ) : ℕ := Nat.log 2 n + 1

theorem depth_tendsto : Tendsto depth atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ b)] with n hn
  have hb : b ≤ Nat.log 2 n :=
    (Nat.log_pow (show 1 < 2 by decide) b).symm.le.trans (Nat.log_mono_right hn)
  exact hb.trans (Nat.le_succ _)

lemma square_le_exp {i : ℕ} (h : 6 ≤ i) : (i + 1) * (i + 1) ≤ 2 ^ i := by
  induction i, h using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ]
    nlinarith

lemma depth_square {n : ℕ} (hn : 64 ≤ n) : depth n * depth n ≤ n := by
  have hh : 6 ≤ Nat.log 2 n :=
    (Nat.log_pow (show 1 < 2 by decide) 6).symm.le.trans (Nat.log_mono_right hn)
  exact (square_le_exp hh).trans (Nat.pow_log_le_self _ (by omega))

variable {Ω J : Set ℂ} {P Q W : ℂ → ℂ} {d q : ℝ} {n : ℕ}

theorem Budget.controlled (h : Budget P Q W Ω J d q n) (hq : 0 ≤ q)
    (hq' : q ≤ 1) (hn : 64 ≤ n) : Controlled P Q W Ω J d q (depth n) := by
  have hn' : n < 2 ^ depth n := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨h.real, h.analytic, ?_, h.comparison, ?_⟩
  · intro x hx
    exact (h.small x hx).trans (pow_le_pow_of_le_one hq hq' (depth_square hn))
  obtain ⟨Z, hZ, hz⟩ := h.zeros
  refine ⟨Z, hZ.trans_lt hn', ?_⟩
  intro ε he hed z hΩ hd
  obtain ⟨h₁, h₂⟩ := hz ε he hed z hΩ hd
  refine ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ he.le) (norm_nonneg _))⟩
  exact_mod_cast hn'.le

end AnalyticOverlaps.Field
