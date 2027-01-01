import PNShiftBound

/-! # A Gaussian deviation estimate for power-decaying measures -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory

namespace Deviation.Series

variable (S : Series)

theorem gaussian {μ : Measure ℝ} [IsFiniteMeasure μ] {A β : ℝ}
    (hA : 0 ≤ A)
    (hf : ∀ (k : ℕ) (h : ℝ), S.w k ≤ |h| →
      ‖fourier μ h‖ ≤ A * Real.exp (-β*k))
    {d u : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/8) (hb : 2*d ≤ β)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (n : ℕ) :
    Real.exp (d*u^2*n/4) * μ.real {x | u*n ≤ ∑ i ∈ range n, S.row i x} ≤
      μ.real Set.univ + A*Real.exp β := by
  let k := ⌊u*n/2⌋₊
  have hk : (k:ℝ) ≤ u*n/2 := Nat.floor_le (by positivity)
  have hk' : u*n/2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkn : k ≤ n := by
    have l := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) hu'
    have h : (k:ℝ) ≤ n := by linarith
    exact_mod_cast h
  have ht : d*u ≤ 1/2 := by linarith [mul_le_of_le_one_right hd hu']
  have hfc : ∀ h : ℝ, (S.shifted k).w 0 ≤ |h| →
      ‖fourier μ h‖ ≤ A * Real.exp (-β*k) := hf k
  have estimate := (S.shifted k).tail_bound μ (mul_nonneg hd hu) ht hfc (n-k) (u*n/2)
  have sub := measureReal_mono (μ := μ) (S.remove_prefix hkn hk)
  refine (mul_le_mul (Real.exp_le_exp.mpr (effective_rate hd hd')) sub
    measureReal_nonneg (Real.exp_pos _).le).trans (estimate.trans ?_)
  exact add_le_add le_rfl (effective_cost hA hd hu hb hk'.le)

theorem freq_geometric (k : ℕ) : (2:ℝ)^k * S.w 0 ≤ S.w k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans (S.twice k)

theorem power_profile {μ : Measure ℝ} {A β : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ β)
    (hf : ∀ h : ℝ, S.w 0 ≤ |h| → ‖fourier μ h‖ ≤ A * |h| ^ (-β))
    (k : ℕ) (h : ℝ) (hh : S.w k ≤ |h|) :
    ‖fourier μ h‖ ≤ (A * S.w 0 ^ (-β)) * Real.exp (-(Real.log 2 * β)*k) := by
  have h1 := (S.freq_geometric k).trans hh
  have hp := S.pos
  have h2 : S.w 0 ≤ |h| := by
    have he : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    exact (le_mul_of_one_le_left hp.le he).trans h1
  refine (hf h h2).trans ?_
  rw [Real.rpow_def_of_pos (hp.trans_le h2),Real.rpow_def_of_pos hp,mul_assoc,
    ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
  have q := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) hp.ne',Real.log_pow] at q
  linarith [mul_le_mul_of_nonneg_right q hb]

theorem power_tail {μ : Measure ℝ} [IsFiniteMeasure μ] {A β : ℝ}
    (hA : 0 ≤ A) (hb : 0 ≤ β)
    (hf : ∀ h : ℝ, S.w 0 ≤ |h| → ‖fourier μ h‖ ≤ A * |h| ^ (-β))
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (n : ℕ) :
    Real.exp ((min (1/8) (Real.log 2 * β/2))*u^2*n/4) *
      μ.real {x | u*n ≤ ∑ i ∈ range n, S.row i x} ≤
        μ.real Set.univ + (A * S.w 0 ^ (-β))*Real.exp (Real.log 2 * β) := by
  have hw := S.pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have low : 0 ≤ min (1/8) (Real.log 2 * β/2) := le_min (by positivity) (by positivity)
  have high : 2 * min (1/8) (Real.log 2 * β/2) ≤ Real.log 2 * β := by
    linarith [min_le_right (1/8:ℝ) (Real.log 2 * β/2)]
  exact S.gaussian (by positivity) (S.power_profile hA hb hf)
    low (min_le_left _ _) high hu hu' n

end Deviation.Series

end Normality
