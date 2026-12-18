import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import ConditionalPowers.GaussianPairs

/-! The actual parameter Fourier series, once its coefficients
are summable, and the cutoff-box coefficient identity. -/
noncomputable section
namespace ConditionalPowers.TorusSeries

open MeasureTheory Set ContinuousMap UnitAddTorus GaussianPairs
open scoped FourierTransform Topology
variable {D : Type*} [Fintype D]

/-- A summable family of actual torus coefficients produces the
a.e. limit input of the modal energy bound in any enumeration. -/
theorem enumerated_torus_series (f : C(UnitAddTorus D,ℂ)) (h : Summable (mFourierCoeff f))
    (e : ℕ ≃ (D → ℤ)) (x : UnitAddTorus D) :
    Filter.Tendsto (fun n : ℕ => ∑ j∈Finset.range n,
      mFourierCoeff f (e j) * mFourier (e j) x) Filter.atTop (𝓝 (f x)) := by
  have H : HasSum (fun j : ℕ => mFourierCoeff f (e j) * mFourier (e j) x) (f x) :=
    (e.hasSum_iff).mpr (hasSum_mFourier_series_apply_of_summable h x)
  exact H.tendsto_sum_nat

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A frequency coefficient integrated on a box containing the
support of the cutoff is its ordinary Fourier transform at that
frequency. This identity does not approximate the integral by a
finite grid. -/
theorem cutoff_box_coefficient (g : V → ℂ) (S : Set V) (hS : ∀ x∉S,g x=0) (w : V) :
    (∫ x in S, wave w x * g x) = 𝓕 g w := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [hS x hx,mul_zero]),Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul]
  unfold wave
  congr 2
  rw [real_inner_comm]

end ConditionalPowers.TorusSeries
