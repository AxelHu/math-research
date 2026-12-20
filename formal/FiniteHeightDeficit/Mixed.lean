import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! Mixed differences vanish off the positive ratio rays. Other columns
are allowed through an arbitrary integrable row function W. -/

noncomputable section
namespace FiniteHeightDeficit
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {U V W : Ω → ℝ} {a b c d : ℝ}

def row (U V W : Ω → ℝ) (x y : ℝ) (w : Ω) :=
  max (max (x * U w) (y * V w)) (W w)

def support (μ : Measure Ω) (U V W : Ω → ℝ) (x y : ℝ) :=
  ∫ w, row U V W x y w ∂μ

theorem row_integrable (hu : Integrable U μ) (hv : Integrable V μ)
    (hw : Integrable W μ) (x y : ℝ) :
    Integrable (row U V W x y) μ :=
  ((hu.const_mul x).sup (hv.const_mul y)).sup hw

omit [MeasurableSpace Ω] in
theorem row_rectangle (w : Ω) (W : Ω → ℝ) (hu : 0 ≤ U w) (hv : 0 ≤ V w)
    (hab : a ≤ b) (hcd : c ≤ d) (h : a*U w ≥ d*V w ∨ b*U w ≤ c*V w) :
    row U V W a c w + row U V W b d w =
      row U V W a d w + row U V W b c w := by
  have h₁ := mul_le_mul_of_nonneg_right hab hu
  have h₂ := mul_le_mul_of_nonneg_right hcd hv
  unfold row
  rcases h with h|h
  · rw [max_eq_left (h₂.trans h),max_eq_left (h.trans h₁),max_eq_left h,
      max_eq_left (h₂.trans (h.trans h₁))]
  · rw [max_eq_right (h₁.trans h),max_eq_right (h.trans h₂),
      max_eq_right (h₁.trans (h.trans h₂)),max_eq_right h,add_comm]

theorem support_rectangle (hu : Integrable U μ) (hv : Integrable V μ)
    (hw : Integrable W μ) (hu0 : ∀ w, 0 ≤ U w) (hv0 : ∀ w, 0 ≤ V w)
    (hab : a ≤ b) (hcd : c ≤ d) (h : ∀ w, a*U w ≥ d*V w ∨ b*U w ≤ c*V w) :
    support μ U V W a c + support μ U V W b d =
      support μ U V W a d + support μ U V W b c := by
  have hi := row_integrable hu hv hw
  unfold support
  rw [← integral_add (hi a c) (hi b d),← integral_add (hi a d) (hi b c)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => row_rectangle w W (hu0 w) (hv0 w) hab hcd (h w)

end FiniteHeightDeficit
