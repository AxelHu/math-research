import SliceOscillations.Extrema.AngularEvents

/-! Translation invariance turns the cost of smoothing every threshold
into a sum of one-variable errors. The uniform estimate works even when
the individual lag events are identical. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Margins

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Intersections AngularEvents

variable {d : ℕ}

def margin (n : ℕ) (t : Fin d → ℝ) (l : Fin d → ℕ) (j : Fin d) (x : Torus) :=
  Ramp.gap n (t j) (Angles.phase (x+l j • Rotation.shift))

theorem finite (n : ℕ) (t : Fin d → ℝ) (l : Fin d → ℕ) (j : Fin d) :
    Integrable (margin n t l j) volume :=
  Integrable.of_bound
    (((Ramp.continuous_gap n (t j)).measurable.comp
      (Angles.phase_meas.comp (measurable_id.add measurable_const))).aestronglyMeasurable)
    1 (ae_of_all _ fun x => by
      rw [margin,Real.norm_of_nonneg (Ramp.gap_bound _ _ _).1]
      exact (Ramp.gap_bound _ _ _).2)

theorem rotation (n : ℕ) (t : Fin d → ℝ) (l : Fin d → ℕ) (j : Fin d) :
    (∫ x, margin n t l j x) = Ramp.mean n (t j) :=
  integral_add_right_eq_self (fun x => Ramp.gap n (t j) (Angles.phase x))
    (l j • Rotation.shift)

def total (n : ℕ) (t : Fin d → ℝ) :=
  (∑ j, Ramp.mean n (t j)) / (volume : Measure Torus).real univ

theorem uniform (n : ℕ) (t : Fin d → ℝ) (l : Fin d → ℕ) :
    WindowLaw.joint l (score 1 n t) - WindowLaw.joint l (score 0 n t) ≤ total n t := by
  have i := AngularEvents.integrable 1 n t l
  have a := AngularEvents.integrable 0 n t l
  have b : Integrable (fun x => ∑ j, margin n t l j x) volume :=
    integrable_finset_sum Finset.univ fun j _ => finite n t l j
  have j := integral_mono (i.sub a) b (fun x => Intersections.error n t (point l x))
  have e : (∫ x, ∑ j, margin n t l j x) = ∑ j, Ramp.mean n (t j) := by
    rw [integral_finset_sum _ (fun k _ => finite n t l k)]
    exact Finset.sum_congr rfl fun k _ => rotation n t l k
  rw [AngularEvents.joint,AngularEvents.joint,← sub_div,← integral_sub i a,total,← e]
  exact div_le_div_of_nonneg_right j measureReal_nonneg

theorem limit {t : Fin d → ℝ} (h : ∀ j, Ramp.regular (t j)) :
    Tendsto (fun n => total n t) atTop (𝓝 0) := by
  have a := tendsto_finset_sum (f := fun j n => Ramp.mean n (t j)) (a := fun _ => 0)
    Finset.univ (fun j _ => Ramp.small (h j))
  simpa only [total,Finset.sum_const_zero,zero_div] using
    a.div_const ((volume : Measure Torus).real univ)

theorem choose {t : Fin d → ℝ} (h : ∀ j, Ramp.regular (t j)) {ε : ℝ} (p : 0 < ε) :
    ∃ n : ℕ, ∀ l : Fin d → ℕ,
      mass l t - ε < WindowLaw.joint l (score 0 n t) ∧
      WindowLaw.joint l (score 1 n t) < mass l t + ε := by
  obtain ⟨n,b⟩ := ((limit h).eventually (gt_mem_nhds p)).exists
  refine ⟨n,fun l => ?_⟩
  have a := (uniform n t l).trans_lt b
  constructor <;> linarith [(bracket n t l).1,(bracket n t l).2]

end SliceOscillations.Extrema.Margins
