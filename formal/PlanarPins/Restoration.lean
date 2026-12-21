import PlanarPins.AngularSaving

/-! Restoring the pin and source factors before taking the square root. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


def aperture (t R : ℝ) := R^(-bend t+xi t)
def pinWeight (t R : ℝ) := R^(eta t)*(aperture t R)^2
def sourceWeight (t R : ℝ) := R^(-rho t+eta t)

def restoration (t R : ℝ) :=
  R*(pinWeight t R/(aperture t R)^2)*aperture t R*sourceWeight t R / √(R*aperture t R)

theorem restore_eq (t : ℝ) {R : ℝ} (hr : 0 < R) :
    restoration t R = R^(xi t/2+2*eta t) := by
  have hp : 0 < aperture t R := rpow_pos_of_pos hr _
  unfold restoration pinWeight sourceWeight
  rw [mul_div_cancel_right₀ _ (pow_pos hp 2).ne',sqrt_eq_rpow,aperture]
  rw [mul_comm R (R^(-bend t+xi t)),←rpow_add_one hr.ne',
    ←rpow_mul hr.le,mul_comm R (R^(eta t)),←rpow_add_one hr.ne',←rpow_add hr,←rpow_add hr,
    ←rpow_sub hr]
  congr 1
  unfold bend stop rho
  ring

variable {t R C D a A B H n M E : ℝ}
  {X I J F : Type*} [Fintype X] [Fintype I] [Fintype J] [MeasurableSpace F]
  {ν : Measure F} [IsProbabilityMeasure ν] {T : AngularField X I ν H}
  {μ : Cloud X} {P : Channels X I J a A B}

/-- The constant can absorb fixed geometric chart and norm constants.
The conclusion is a bound on the squared norm averaged over pins. -/
theorem Incidence.negative (Z : F → ℝ) (hz : Integrable Z ν)
    (L : Incidence T μ P n M E) (h : Rates t R C a A B H n M E) (l : Line t)
    (hs : 0 ≤ D) (hZ : ∀ p, 0 ≤ Z p)
    (test : ∀ p, ∃ (w : I → ℝ) (s : Finset I),
      Z p ≤ ∑ i, w i*T.score μ p i ∧
        s.card ≤ D*R^(3*margin t/5) ∧ (∀ i, w i ≤ 1) ∧ (∀ i ∉ s, w i ≤ R^(-xi t))) :
    restoration t R * (∫ p, Z p ∂ν) ≤ binCost C D*R^(-9*xi t/25) := by
  have hr := h.cutoff.base
  have hs' : Scale R (binCost C D) (-xi t+12*eta t) (∫ p, Z p ∂ν) :=
    ⟨hr,integral_nonneg hZ,L.weighted Z hz h l hs test⟩
  rw [restore_eq t (zero_lt_one.trans_le hr),mul_comm]
  exact ((hs'.shift (xi t/2+2*eta t)).exponent (by unfold eta;linarith)).bound

end PlanarPins
