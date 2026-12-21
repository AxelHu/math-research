import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Real observations of a finite signal in standard Gaussian noise

The alphabet can carry several labels for the same signal value. The entropy
uses the combined mass of each fibre. The common normalizing constant of
the Gaussian densities cancels in the score and the information ratio.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset

namespace EntropyIncrements.Gauss

abbrev std : Measure ℝ := gaussianReal 0 1

def bell (x : ℝ) : ℝ := exp (-(x^2) / 2)

variable {Ω : Type*} [Fintype Ω]

def atom (w Y : Ω → ℝ) (i : Ω) : ℝ :=
  ∑ j, if Y j = Y i then w j else 0

def entropy (w Y : Ω → ℝ) : ℝ :=
  ∑ i, w i * (-log (atom w Y i))

def mix (w Y : Ω → ℝ) (t x : ℝ) : ℝ :=
  ∑ i, w i * bell (x - exp t * Y i)

def score (w Y : Ω → ℝ) (t x : ℝ) : ℝ :=
  (∑ i, w i * bell (x - exp t * Y i) * (exp t * Y i - x)) / mix w Y t x

def sample (w Y : Ω → ℝ) (t : ℝ) (i : Ω) (g : ℝ) : ℝ :=
  score w Y t (g + exp t * Y i)

def curve (w Y : Ω → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * ∫ g, log (bell g / mix w Y t (g + exp t * Y i)) ∂std

def fisher (w Y : Ω → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * ∫ g, sample w Y t i g ^ 2 ∂std

end EntropyIncrements.Gauss
