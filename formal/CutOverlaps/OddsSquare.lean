import CutOverlaps.OddsMeasure
import Mathlib.Algebra.QuadraticDiscriminant

/-! Integrate the quadratic inequality before optimising.
This treats zero dispersion on either side directly. -/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps.Dictionary.Odds
open Narrow

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {C : Set Ω} {U V : Ω → ℝ}

theorem polynomial (live : 0 < μ.real C) (ind : apart μ C U V) (b : Bool) (r : ℝ) :
    0 ≤ (9/2*spread μ C U)*(r*r) +
      (-(∫ u, μ.real C * cost μ C U V b u))*r + 9/2*spread μ C V := by
  have h := integral_mono ((cost_i live ind b).mul_const r)
    ((((tail_i μ C U b).const_mul (r*r)).add (tail_i μ C V b)).const_mul (9:ℝ))
    (fun u => quadratic live ind b u r)
  simp only [Pi.add_apply,integral_mul_const,integral_const_mul] at h
  rw [integral_add ((tail_i μ C U b).const_mul (r*r)) (tail_i μ C V b),
    integral_const_mul] at h
  rw [←total_tail μ C U b,←total_tail μ C V b,integral_const_mul]
  linarith only [h]

theorem integrated (live : 0 < μ.real C) (ind : apart μ C U V) (b : Bool) :
    (∫ u, μ.real C * cost μ C U V b u) ≤ 9*Real.sqrt (spread μ C U * spread μ C V) := by
  have h := discrim_le_zero (polynomial live ind b)
  unfold discrim at h
  apply (div_le_iff₀' (by norm_num : (0:ℝ)<9)).mp
  apply Real.le_sqrt_of_sq_le
  nlinarith only [h]

omit [MeasurableSingletonClass Ω] [Fintype Ω] [IsFiniteMeasure μ]

theorem flip_left (ind : apart μ C U V) : apart μ C (-U) V :=
  fun f g => ind (fun t => f (-t)) g

theorem flip_right (ind : apart μ C U V) : apart μ C U (-V) :=
  fun f g => ind f (fun t => g (-t))

end CutOverlaps.Dictionary.Odds
