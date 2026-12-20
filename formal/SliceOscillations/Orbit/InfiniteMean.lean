import SliceOscillations.Orbit.Truncation

/-! Fatou on a single period forces the angular means of continuous
minorants to be unbounded. This step avoids any exceptional starting angle. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.InfiniteMean

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Real Spectrum Distribution Truncation

def liftMeasure : Measure ℝ := volume.restrict (Ioc 0 (0+2*π))

theorem preserves : MeasurePreserving (fun x : ℝ => (x : Torus)) liftMeasure volume :=
  AddCircle.measurePreserving_mk (2*π) 0

def lift (U : Set Torus) (n : ℕ) (x : ℝ) := approx U n (x:Torus)

theorem integrable (U : Set Torus) (n : ℕ) : Integrable (lift U n) liftMeasure :=
  preserves.integrable_comp_of_integrable
    ((Truncation.continuous U n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem mapped (U : Set Torus) (n : ℕ) :
    (∫⁻ x, ‖lift U n x‖ₑ ∂liftMeasure) = ENNReal.ofReal (∫ x, approx U n x) := by
  rw [← ofReal_integral_norm_eq_lintegral_enorm (integrable U n)]
  have h (x : ℝ) : ‖lift U n x‖ = approx U n (x:Torus) :=
    Real.norm_of_nonneg (Truncation.nonneg _ _ _)
  simp_rw [h]
  rw [← integral_map preserves.measurable.aemeasurable
      (Truncation.continuous U n).aestronglyMeasurable,preserves.map_eq]

theorem impossible {U : Set Torus} (h : ¬ Summable (PerfectSupport.amplitudes U)) :
    ¬ Integrable (fun t : ℝ => value U (t:Torus)) liftMeasure := by
  intro u
  apply Dini.divergence h Real.pi_pos
  have i : IntegrableOn (fun t : ℝ => value U (t:Torus)) (Ioc 0 (0+2*π)) volume := u
  have b : Ioc (0:ℝ) π ⊆ Ioc 0 (0+2*π) :=
    Ioc_subset_Ioc_right (by linarith [Real.pi_pos])
  apply (i.mono_set b).congr_fun _ measurableSet_Ioc
  intro t v
  have a : ‖(t:Torus)‖ = t := by
    rw [(AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').mpr]
    · exact abs_of_pos v.1
    rw [abs_of_pos v.1,abs_of_pos Real.two_pi_pos]
    linarith [v.2]
  simp only [Truncation.value,Dini.kernel,a]

theorem unbounded {U : Set Torus} (h : ¬ Summable (PerfectSupport.amplitudes U)) (K : ℝ) :
    ∃ n, K < ErgodicMean.mean volume (approx U n) := by
  by_contra! bound
  apply impossible h
  refine integrable_of_tendsto (G := lift U)
    (ae_of_all _ fun x => Truncation.point U (x:Torus))
    (fun n => (integrable U n).aestronglyMeasurable) ?_
  let B := ENNReal.ofReal (K * (volume : Measure Torus).real univ)
  apply ne_top_of_le_ne_top (show B ≠ ∞ from ENNReal.ofReal_ne_top)
  refine Filter.liminf_le_of_le (h := ?_)
  intro b hb
  obtain ⟨n,v⟩ := hb.exists
  rw [mapped] at v
  have p : 0 < (volume : Measure Torus).real univ := measureReal_univ_pos
  exact v.trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ p).mp (bound n)))

end SliceOscillations.Orbit.InfiniteMean
