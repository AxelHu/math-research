import PNBandProduct
import PNExponential

/-! # An exponential tail estimate from high-frequency decay -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory

namespace Deviation.Series

variable (S : Series) (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem deviation {t δ : ℝ} (ht : 0 ≤ t)
    (hf : ∀ h : ℝ, S.w 0 ≤ |h| → ‖fourier μ h‖ ≤ δ)
    (n : ℕ) :
    ‖S.coeff μ t n 0 - S.coeff μ t 0 0‖ ≤ δ*((1+t)^n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : S.w n ≤ |0+S.w n| := by rw [zero_add,abs_of_pos (S.pos_all n)]
    have hm : S.w n ≤ |0-S.w n| := by rw [zero_sub,abs_neg,abs_of_pos (S.pos_all n)]
    have h1 := S.step_error μ ht n (S.high μ ht hf n _ hp) (S.high μ ht hf n _ hm)
    have tri := dist_triangle (S.coeff μ t (n+1) 0) (S.coeff μ t n 0) (S.coeff μ t 0 0)
    simp only [dist_eq_norm] at tri
    refine tri.trans ((add_le_add h1 ih).trans (le_of_eq ?_))
    ring

theorem integral_bound {t δ : ℝ} (ht : 0 ≤ t)
    (hf : ∀ h : ℝ, S.w 0 ≤ |h| → ‖fourier μ h‖ ≤ δ)
    (n : ℕ) :
    (∫ x, S.density t n x ∂μ) ≤ μ.real Set.univ + δ*((1+t)^n-1) := by
  have h := S.deviation μ ht hf n
  rw [S.unweighted, S.unweighted, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  have he : (∫ x, S.density t 0 x ∂μ) = μ.real Set.univ := by
    simp [density, integral_const]
  rw [he] at h
  linarith [le_abs_self ((∫ x, S.density t n x ∂μ) - μ.real Set.univ)]

/-- No moment or independence hypothesis on the rows is needed. -/
theorem tail_bound {t δ : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hf : ∀ h : ℝ, S.w 0 ≤ |h| → ‖fourier μ h‖ ≤ δ)
    (n : ℕ) (a : ℝ) :
    Real.exp (t*a-2*t^2*n) * μ.real {x | a ≤ ∑ i ∈ range n, S.row i x} ≤
      μ.real Set.univ + δ*((1+t)^n-1) :=
  (markov S.row S.row_le ht ht' n (S.density_int μ t n) a).trans
    (S.integral_bound μ ht hf n)

end Deviation.Series

end Normality
