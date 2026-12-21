import CriticalPartners.Scales
import Mathlib.Data.Nat.Log

/-! The window deviation dominates the discarded source error and the
quadratic variation cost. The parameter L is a genuine binary length. -/

noncomputable section

namespace CriticalPartners

open Filter Real
open scoped Topology

def width (n : ℕ) : ℕ := (Nat.log 2 n).succ

theorem width_covers (n : ℕ) : n ≤ 2 ^ width n :=
  (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le

theorem width_cost {n : ℕ} (hn : 2 ≤ n) {g : ℝ}
    (hg : (log n / log 2) ^ 2 ≤ g) :
    1 ≤ g ∧ (width n : ℝ) ^ 2 ≤ 4 * g := by
  have hℓ : 0 < log 2 := log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hlo : 1 ≤ (Nat.log 2 n : ℝ) := by
    exact_mod_cast Nat.log_pos (by norm_num : 1 < 2) hn
  have hup : (Nat.log 2 n : ℝ) ≤ log n / log 2 := by
    rw [le_div_iff₀ hℓ, ← log_pow]
    exact log_le_log (by positivity) hpow
  have h₂ := pow_le_pow_left₀ (by positivity) hup 2
  unfold width
  rw [Nat.cast_succ]
  constructor
  · nlinarith
  · nlinarith

variable {ρ g : ℕ → ℝ}

theorem dominate_multiple (hr : Tendsto ρ atTop (𝓝[>] 0))
    (hrel : ∀ᶠ n in atTop, g n = (n : ℝ) * ρ n) (B : ℝ) :
    ∀ᶠ n in atTop, B * g n ≤ (n : ℝ) * guard (ρ n) ^ 2 := by
  filter_upwards [hrel, (guard_dominates hr).eventually (eventually_ge_atTop B),
    (tendsto_nhdsWithin_iff.mp hr).2] with n h hdom hp
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp hdom) (Nat.cast_nonneg n)

/-- A single deviation works for every window of relative size at least δ. -/
def deviation (δ : ℝ) (ρ : ℕ → ℝ) (n : ℕ) : ℝ :=
  δ * (n : ℝ) * guard (ρ n) / 8

theorem eventual_budget (hr : Tendsto ρ atTop (𝓝[>] 0))
    (hrel : ∀ᶠ n in atTop, g n = (n : ℝ) * ρ n)
    (hlow : ∀ᶠ n : ℕ in atTop, (log n / log 2) ^ 2 ≤ g n)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) {D : ℕ} (hD : 0 < D) (M : ℝ) :
    ∀ᶠ n in atTop, 0 < n ∧ 0 < deviation δ ρ n ∧
      M * g n ≤ deviation δ ρ n ∧
      M * g n ≤ deviation δ ρ n ^ 2 / (16 * ((n : ℝ) * D)) ∧
      ∀ j : ℕ, δ * n ≤ ((n - j : ℕ) : ℝ) →
        2 * deviation δ ρ n + (D * (width n : ℝ) ^ 2 + C) ≤
          ((n - j : ℕ) : ℝ) * guard (ρ n) / 2 := by
  filter_upwards [hlow, eventually_ge_atTop 2,
    (tendsto_nhdsWithin_iff.mp (guard_limit hr)).2,
    (tendsto_nhdsWithin_iff.mp (guard_limit hr)).1.eventually_lt_const zero_lt_one,
    dominate_multiple hr hrel (4 * (4 * D + C) / δ),
    dominate_multiple hr hrel (8 * M / δ),
    dominate_multiple hr hrel (1024 * D * M / δ ^ 2)] with n hl hn hpos hv h₁ h₂ h₃
  have hn' : 0 < n := by omega
  have hn'' : 0 < (n : ℝ) := by exact_mod_cast hn'
  change 0 < guard (ρ n) at hpos
  have hlin : (n : ℝ) * guard (ρ n) ^ 2 ≤ n * guard (ρ n) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hn''.le
  have hdiv (B a b d : ℝ) (hd : 0 < d) (h : B / d * a ≤ b) : B * a ≤ b * d := by
    rw [div_mul_eq_mul_div] at h
    exact (div_le_iff₀ hd).mp h
  have hw₁ := hdiv _ _ _ _ hδ (h₁.trans hlin)
  have hw₂ := hdiv _ _ _ _ hδ (h₂.trans hlin)
  have hw₃ := hdiv _ _ _ _ (pow_pos hδ 2) h₃
  unfold deviation
  refine ⟨hn', by positivity, by linarith only [hw₂], ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity : 0 < 16 * ((n : ℝ) * D))]
    linarith only [mul_le_mul_of_nonneg_left hw₃ hn''.le]
  · intro j hj
    obtain ⟨hg, hlength⟩ := width_cost hn hl
    have hc := mul_le_mul_of_nonneg_left hg hC
    have hcost := mul_le_mul_of_nonneg_left hlength (Nat.cast_nonneg D)
    have hrun := mul_le_mul_of_nonneg_right hj hpos.le
    linarith only [hw₁, hcost, hc, hrun]

end CriticalPartners
