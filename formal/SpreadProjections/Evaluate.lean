import SpreadProjections.Power

/-! From terminal energy to a local L¹ estimate on the initial event. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


open Real

theorem Law.square_ev {Ω : Type*} [Fintype Ω] (μ : Law Ω) (Y : Ω → ℝ) :
    (μ.ev Y)^2 ≤ μ.ev (fun x => (Y x)^2) := by
  have h : μ.ev (fun x => (2 * μ.ev Y) * Y x - (μ.ev Y)^2) ≤
      μ.ev (fun x => (Y x)^2) :=
    μ.ev_mono fun x _ => by nlinarith only [sq_nonneg (Y x - μ.ev Y)]
  rw [Law.ev_sub, Law.ev_scale, Law.ev_const] at h
  linarith

namespace Tilt

variable {Ω H : Type*} [Fintype Ω] {J : ℕ} (D : Tilt Ω H J)

theorem evaluated {M : ℝ} (hm : 0 ≤ M) (Y : Ω → ℝ)
    (hy : ∀ x, D.E x → (Y x)^2 ≤ M^2 * D.A 0 x) :
    D.μ.ev (fun x => if D.E x then |Y x| else 0) ≤ M * √D.delta := by
  have h := D.μ.square_ev (fun x => if D.E x then |Y x| else 0)
  have ht : D.μ.ev (fun x => (if D.E x then |Y x| else 0)^2) ≤
      D.μ.ev (fun x => M^2 * D.start x) := by
    refine D.μ.ev_mono fun x _ => ?_
    by_cases hx : D.E x
    · simpa [start, hx] using hy x hx
    · simp [start,hx]
  rw [Law.ev_scale] at ht
  have hs := le_sqrt_of_sq_le (h.trans ht)
  rwa [sqrt_mul (sq_nonneg M), sqrt_sq_eq_abs, abs_of_nonneg hm] at hs

theorem evaluate_power {M C R c : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ C) (hr : 0 < R) (Y : Ω → ℝ)
    (hy : ∀ x, D.E x → (Y x)^2 ≤ M^2 * D.A 0 x) (hd : D.delta ≤ C * R ^ (-c)) :
    D.μ.ev (fun x => if D.E x then |Y x| else 0) ≤ M * √C * R ^ (-(c/2)) := by
  refine (D.evaluated hm Y hy).trans ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt hd) hm).trans_eq ?_)
  rw [sqrt_mul hc, sqrt_eq_rpow (R ^ (-c)), ← rpow_mul hr.le, mul_assoc]
  rw [show -c * (1/2 : ℝ) = -(c/2) by ring]

end Tilt

end SpreadProjections
