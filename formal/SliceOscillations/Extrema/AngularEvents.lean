import SliceOscillations.Extrema.Intersections

/-! The angular target for a tuple of strict exceedances is an actual
Haar mass. Its continuous upper and lower bounds admit direct integral comparisons. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.AngularEvents

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Intersections

local instance circleMeas : MeasurableSpace Circle := borel Circle
local instance circleBorel : BorelSpace Circle := ⟨rfl⟩

variable {d : ℕ}

def point (l : Fin d → ℕ) (x : Torus) :=
  (e x,fun j => Angles.phase (x+l j • Rotation.shift))

theorem measurable (l : Fin d → ℕ) : Measurable (point l) :=
  e.continuous.measurable.prodMk (measurable_pi_lambda _ fun _ =>
    Angles.phase_meas.comp (measurable_id.add measurable_const))

def domain (l : Fin d → ℕ) (t : Fin d → ℝ) :=
  {x : Torus | ∀ j, t j < Angles.phase (x+l j • Rotation.shift)}

theorem domain_meas (l : Fin d → ℕ) (t : Fin d → ℝ) : MeasurableSet (domain l t) := by
  have eq : domain l t = ⋂ j, {x : Torus | t j < Angles.phase (x+l j • Rotation.shift)} := by
    ext; simp [domain]
  rw [eq]
  exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const
    (Angles.phase_meas.comp (measurable_id.add measurable_const))

def mass (l : Fin d → ℕ) (t : Fin d → ℝ) :=
  volume.real (domain l t) / (volume : Measure Torus).real univ

def approximant (b : ℝ) (n : ℕ) (t : Fin d → ℝ) (l : Fin d → ℕ) (x : Torus) :=
  score b n t (point l x)

theorem integrable (b : ℝ) (n : ℕ) (t : Fin d → ℝ) (l : Fin d → ℕ) :
    Integrable (approximant b n t l) volume :=
  Integrable.of_bound
    (((Intersections.continuous b n t).measurable.comp (measurable l)).aestronglyMeasurable)
    1 (ae_of_all _ fun x => by
      rw [approximant,Real.norm_of_nonneg (bound _ _ _ _).1]
      exact (bound _ _ _ _).2)

theorem joint (b : ℝ) (n : ℕ) (t : Fin d → ℝ) (l : Fin d → ℕ) :
    WindowLaw.joint l (score b n t) =
      (∫ x, approximant b n t l x) / (volume : Measure Torus).real univ := by
  simp only [WindowLaw.joint,ErgodicMean.mean,approximant,point,Angles.phase,Rotation.step]

theorem indicator (l : Fin d → ℕ) (t : Fin d → ℝ) :
    (fun x => event t (point l x)) = (domain l t).indicator (fun _ => (1:ℝ)) := by
  funext x
  simp [event,Set.indicator,domain,point]

theorem mass_formula (l : Fin d → ℕ) (t : Fin d → ℝ) :
    (∫ x, event t (point l x)) = volume.real (domain l t) := by
  rw [indicator]
  exact integral_indicator_one (domain_meas _ _)

theorem bracket (n : ℕ) (t : Fin d → ℝ) (l : Fin d → ℕ) :
    WindowLaw.joint l (score 0 n t) ≤ mass l t ∧ mass l t ≤ WindowLaw.joint l (score 1 n t) := by
  have valid : Integrable (fun x => event t (point l x)) volume := by
    rw [indicator]
    exact (integrable_const _).indicator (domain_meas _ _)
  rw [joint,joint,mass,← mass_formula]
  exact ⟨div_le_div_of_nonneg_right
    (integral_mono (integrable _ _ _ _) valid (fun x => (sandwich n t (point l x)).1))
    measureReal_nonneg,div_le_div_of_nonneg_right
    (integral_mono valid (integrable _ _ _ _) (fun x => (sandwich n t (point l x)).2))
    measureReal_nonneg⟩

end SliceOscillations.Extrema.AngularEvents
