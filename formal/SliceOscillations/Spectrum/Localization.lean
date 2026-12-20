import SliceOscillations.Spectrum.Cut
import SliceOscillations.Spectrum.Coefficients

/-! Local divergence at every nonzero Fourier coefficient.
The phase constraints may use any product of angle circles. A single
product neighbourhood only needs finitely many cutoffs. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Localization

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Residual
variable {I : Type*} {f : Torus → ℂ} {j : ℤ} {W : Set ℤ}

theorem finite (z : I → Torus) (t : I → Set Torus) (S : Finset I)
    (b : ∀ i, t i ∈ 𝓝 (j • z i))
    (sub : ∀ n : ℤ, (∀ i ∈ S, n • z i ∈ t i) → n ∈ W)
    (s : Signal f) (p : fourierCoeff f j ≠ 0) :
    ¬ Summable (Cut.amplitude f W) := by
  classical
  induction S using Finset.induction_on generalizing f W with
  | empty =>
    have eq : W = univ := eq_univ_of_forall fun n => sub n (by simp)
    simpa only [Cut.amplitude,eq,indicator_univ] using Coefficients.divergence s p
  | @insert i S _ ih =>
    obtain ⟨r,q,h⟩ := Metric.mem_nhds_iff.mp (b i)
    let U := {n : ℤ | ∀ u ∈ S, n • z u ∈ t u}
    have a : ∀ n ∈ U, n • z i ∈ ball (j • z i) r → n ∈ W := by
      intro n hn u
      apply sub
      intro k hk
      rcases Finset.mem_insert.mp hk with e|v
      · subst k
        exact h u
      exact hn k v
    intro sum
    exact ih (W := U) (fun _ v => v) (Cut.signal s (z i) j r)
      (Cut.keeps s (z i) q p) (Cut.summable s a sum)

theorem product (s : Signal f) (p : fourierCoeff f j ≠ 0)
    (z : I → Torus) {U : Set (I → Torus)} (u : U ∈ 𝓝 (j • z)) :
    ¬ Summable (Cut.amplitude f {n : ℤ | n • z ∈ U}) := by
  rw [nhds_pi] at u
  obtain ⟨S,t,b,h⟩ := Filter.mem_pi'.mp u
  exact finite z t S b (fun n a => h a) s p

theorem one (s : Signal f) (p : fourierCoeff f j ≠ 0)
    (z : Torus) {U : Set Torus} (u : U ∈ 𝓝 (j • z)) :
    ¬ Summable (Cut.amplitude f {n : ℤ | n • z ∈ U}) := by
  exact finite (fun _ : Unit => z) (fun _ => U) Finset.univ
    (fun _ => u) (fun n a => a () (Finset.mem_univ _)) s p

end SliceOscillations.Spectrum.Localization
