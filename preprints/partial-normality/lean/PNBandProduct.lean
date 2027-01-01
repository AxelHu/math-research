import PNFactor

/-! # Frequency estimates for products at scales growing at least by two -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory
open scoped ComplexConjugate

namespace Deviation.Series

variable (S : Series) (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem extreme {x y z : ℝ} (h : 2*y ≤ |x|) (hz : |z| ≤ y) :
    y ≤ |x+z| := by
  have bound := abs_sub (x+z) z
  rw [add_sub_cancel_right] at bound
  linarith

theorem pos_all (n : ℕ) : 0 < S.w n := by
  induction n with
  | zero => exact S.pos
  | succ n ih => linarith [S.twice n]

theorem step_error {t h B : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (hp : ‖S.coeff μ t n (h+S.w n)‖ ≤ B)
    (hm : ‖S.coeff μ t n (h-S.w n)‖ ≤ B) :
    ‖S.coeff μ t (n+1) h - S.coeff μ t n h‖ ≤ t*B := by
  have control (u z : ℂ) (hu : ‖u‖ ≤ 1) (hz : ‖z‖ ≤ B) :
      ‖((t:ℂ)/2 * u) * z‖ ≤ (t/2)*B := by
    rw [norm_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
      Complex.norm_ofNat]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) hu) hz (norm_nonneg _)
      (by positivity)
  rw [S.recurrence,add_assoc,add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  have hc : ‖conj (S.u n)‖ ≤ 1 := by
    rw [Complex.norm_conj]
    exact S.bound n
  exact (add_le_add (control _ _ (S.bound n) hp) (control _ _ hc hm)).trans (by linarith)

theorem high {t δ : ℝ} (ht : 0 ≤ t)
    (hf : ∀ h : ℝ, S.w 0 ≤ |h| → ‖fourier μ h‖ ≤ δ)
    (n : ℕ) (h : ℝ) (hh : S.w n ≤ |h|) :
    ‖S.coeff μ t n h‖ ≤ δ*(1+t)^n := by
  induction n generalizing h with
  | zero =>
    simpa [coeff,twisted,density,fourier] using hf h hh
  | succ n ih =>
    have h' : 2*S.w n ≤ |h| := (S.twice n).trans hh
    have hn := S.pos_all n
    have hp := ih (h+S.w n) (extreme h' (abs_of_pos hn).le)
    have hm : S.w n ≤ |h-S.w n| := by
      rw [sub_eq_add_neg]
      exact extreme h' (by rw [abs_neg,abs_of_pos hn])
    have h0 := ih h (by linarith)
    have h1 := S.step_error μ ht n hp (ih _ hm)
    calc
      _ ≤ ‖S.coeff μ t (n+1) h - S.coeff μ t n h‖ + ‖S.coeff μ t n h‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ t * (δ*(1+t)^n) + δ*(1+t)^n := add_le_add h1 h0
      _ = _ := by ring

end Deviation.Series

end Normality
