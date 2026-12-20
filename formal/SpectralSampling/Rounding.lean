import SpectralSampling.Law
import Mathlib.Tactic.FinCases

/-!
# The activity, mean and variance of a five-valued sample
-/

namespace SpectralSampling
noncomputable section

/-- Zero, two real outcomes and two imaginary outcomes. -/
def output : Fin 5 → ℂ
  | 0 => 0
  | 1 => 4
  | 2 => -4
  | 3 => 4 * Complex.I
  | 4 => -(4 * Complex.I)

def active (z : ℂ) : ℝ := (|z.re| + |z.im|) / 4

theorem active_nonneg (z : ℂ) : 0 ≤ active z := by
  unfold active
  positivity

theorem active_le (z : ℂ) : active z ≤ ‖z‖ / 2 := by
  unfold active
  linarith [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]

def outputMass (z : ℂ) : Fin 5 → ℝ
  | 0 => 1 - active z
  | 1 => (|z.re| + z.re) / 8
  | 2 => (|z.re| - z.re) / 8
  | 3 => (|z.im| + z.im) / 8
  | 4 => (|z.im| - z.im) / 8

def rounded (z : ℂ) (h : ‖z‖ ≤ 2) : Law (Fin 5) where
  weight := outputMass z
  nonneg j := by
    fin_cases j <;> norm_num [outputMass] <;>
      linarith [active_le z, le_abs_self z.re, neg_le_abs z.re, le_abs_self z.im,
        neg_le_abs z.im]
  total := by
    rw [Fin.sum_univ_five]
    norm_num [outputMass, active]
    ring

theorem rounded_mean (z : ℂ) (h : ‖z‖ ≤ 2) :
    (rounded z h).cavg output = z := by
  rw [Law.cavg, Fin.sum_univ_five]
  apply Complex.ext <;> norm_num [rounded, outputMass, output, Complex.mul_re,
    Complex.mul_im] <;> ring

theorem rounded_second (z : ℂ) (h : ‖z‖ ≤ 2) :
    (rounded z h).avg (fun j => ‖output j‖^2) = 16 * active z := by
  rw [Law.avg, Fin.sum_univ_five]
  norm_num [rounded, outputMass, output, active, norm_mul]
  ring

variable {T : Type*} [Fintype T]

/-- A time, then an independent rounding conditional on that time. -/
def trial (p : Law T) (g : T → ℂ) (h : ∀ t, ‖g t‖ ≤ 2) : Law (T × Fin 5) :=
  p.draw (fun t => rounded (g t) (h t))

def readout (phase : T → ℂ) (t : T × Fin 5) : ℂ :=
  phase t.1 * output t.2

theorem trial_mean (p : Law T) (g phase : T → ℂ) (h : ∀ t, ‖g t‖ ≤ 2) :
    (trial p g h).cavg (readout phase) = p.cavg (fun t => phase t * g t) := by
  rw [trial, Law.draw_cavg]
  simp only [readout, Law.cavg_mul, rounded_mean]

theorem trial_second (p : Law T) (g phase : T → ℂ) (h : ∀ t, ‖g t‖ ≤ 2)
    (hu : ∀ t, ‖phase t‖ = 1) :
    (trial p g h).avg (fun t => ‖readout phase t‖^2) ≤
      8 * p.avg (fun t => ‖g t‖) := by
  rw [trial, Law.draw_avg, ← Law.avg_mul]
  apply p.avg_le
  intro t
  simp only [readout, norm_mul, hu, one_mul, rounded_second]
  linarith [active_le (g t)]

end
end SpectralSampling
