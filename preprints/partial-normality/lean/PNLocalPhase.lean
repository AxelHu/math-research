import PNWaveSlope

/-! # Freezing the slope at the original digit sample -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory

/-- Units have been rescaled so the independent tail moves the input
by at most one. The slope is measured in units of b^k. -/
structure LocalPhase (b k : ℕ) where
  A : ℝ → ℂ
  F : ℝ → ℝ
  slope : ℝ → ℝ
  ampErr : ℝ
  phaseErr : ℝ
  Ac : Continuous A
  Fc : Continuous F
  sc : Continuous slope
  unit : ∀ x, ‖A x‖ ≤ 1
  amp : ∀ x y, |y-x| ≤ 1 → ‖A y-A x‖ ≤ ampErr
  rem : ∀ x y, |y-x| ≤ 1 →
    |F y - F x - (b:ℝ)^k * slope x * (y-x)| ≤ phaseErr

namespace LocalPhase

variable {b k : ℕ} (G : LocalPhase b k)

def error : ℝ := G.ampErr + 2 * Real.pi * G.phaseErr

def signal (x : ℝ) : ℂ := G.A x * wave (G.F x)

def level (x : ℝ) : ℝ := (b:ℝ)^k * G.slope x

def factor (z x : ℝ) : ℂ :=
  G.A (z+x) * wave (G.F (z+x) - G.level (z+x)*x)

def tangent (z x y : ℝ) : ℂ :=
  G.factor z x * wave (G.level (z+x)*y)

theorem factor_norm (z x : ℝ) : ‖G.factor z x‖ = ‖G.A (z+x)‖ := by
  rw [factor, norm_mul, wave_unit,mul_one]

theorem signal_le (x : ℝ) : ‖G.signal x‖ ≤ 1 := by
  rw [signal,norm_mul,wave_unit,mul_one]
  exact G.unit x

theorem signal_cont : Continuous G.signal :=
  G.Ac.mul (wave_cont.comp G.Fc)

theorem shifted_int (μ : Measure ℝ) [IsFiniteMeasure μ] (z : ℝ) :
    Integrable (fun y => G.signal (z+y)) μ := by
  have h : Continuous (fun y => G.signal (z+y)) :=
    G.signal_cont.comp (continuous_const.add continuous_id)
  exact (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => G.signal_le _))

theorem tangent_int (μ : Measure ℝ) [IsFiniteMeasure μ] (z x : ℝ) :
    Integrable (G.tangent z x) μ := by
  have h : Continuous (G.tangent z x) :=
    continuous_const.mul (wave_cont.comp (continuous_const.mul continuous_id))
  refine (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => ?_))
  rw [tangent,norm_mul,wave_unit,mul_one,G.factor_norm]
  exact G.unit _

theorem tangent_error (z : ℝ) {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ‖G.signal (z+y) - G.tangent z x y‖ ≤ G.error := by
  have h : |(z+y)-(z+x)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hy.1,hx.2],by linarith [hy.2,hx.1]⟩
  rw [signal,tangent,factor,mul_assoc, ← wave_add]
  refine (compare_wave (G.unit (z+x)) _ _).trans
    (add_le_add (G.amp _ _ h) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have id : G.F (z+y) - (G.F (z+x) - G.level (z+x)*x + G.level (z+x)*y) =
      G.F (z+y) - G.F (z+x) - (b:ℝ)^k * G.slope (z+x) * ((z+y)-(z+x)) := by
    unfold level
    ring
  rw [id]
  exact G.rem _ _ h

end LocalPhase

end Normality
