import EntropyIncrements.GaussBase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A periodic Gaussian channel

At logarithmic time t the noise is exp(-t) times a standard Gaussian,
and observations are taken modulo one. The two auxiliary kernels carry
the first and second spatial derivatives with their scale factors removed.
-/

noncomputable section

open ProbabilityTheory Real Finset

namespace EntropySubgroups.Heat

/-- Density on the real line before passing to the quotient. -/
def line (t x : ℝ) : ℝ :=
  exp t * gaussianPDFReal 0 1 (exp t * x)

/-- Density of the wrapped noise. -/
def k (t x : ℝ) : ℝ :=
  ∑' n : ℤ, line t (x + n)

/-- The wrapped density weighted by the negative standard noise. -/
def k₁ (t x : ℝ) : ℝ :=
  ∑' n : ℤ, line t (x + n) * (-(exp t * (x + n)))

/-- The wrapped density weighted by the centred square of the standard noise. -/
def k₂ (t x : ℝ) : ℝ :=
  ∑' n : ℤ, line t (x + n) * ((exp t * (x + n))^2 - 1)

variable {Ω : Type*} [Fintype Ω]

def p (w Y : Ω → ℝ) (t x : ℝ) : ℝ :=
  ∑ i, w i * k t (x - Y i)

def p₁ (w Y : Ω → ℝ) (t x : ℝ) : ℝ :=
  ∑ i, w i * k₁ t (x - Y i)

def p₂ (w Y : Ω → ℝ) (t x : ℝ) : ℝ :=
  ∑ i, w i * k₂ t (x - Y i)

/-- The score in units of the noise standard deviation. -/
def c (w Y : Ω → ℝ) (t x : ℝ) : ℝ :=
  p₁ w Y t x / p w Y t x

def J (w Y : Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, p w Y t x * c w Y t x ^ 2

def h (w Y : Ω → ℝ) (t : ℝ) : ℝ :=
  -(∫ x in (0 : ℝ)..1, p w Y t x * log (p w Y t x))

end EntropySubgroups.Heat
