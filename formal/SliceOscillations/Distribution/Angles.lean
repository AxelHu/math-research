import SliceOscillations.Distribution.Empirical
import SliceOscillations.Transfer.Hits

/-! Ergodic sampling of projection length. The tests are chosen after
the angle, and include every continuous real function. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Angles

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Transfer.Graph Transfer.Affine Averages.Maximal

def len (v : Circle) := volume.real (N v)

def phase (x : Torus) := len (e x)

theorem phase_meas : Measurable phase :=
  Transfer.Sections.width_meas Transfer.Graph.compact.measurableSet

theorem bound (v : Circle) : len v ∈ Icc 0 25 := by
  refine ⟨measureReal_nonneg,?_⟩
  have u := ENNReal.toReal_mono (by norm_num : (25:ℝ≥0∞) ≠ ∞) (N_length v)
  simpa only [len,measureReal_def,ENNReal.toReal_ofNat] using u

abbrev Range := Icc (0:ℝ) 25

def signal (x : Torus) : Range := ⟨phase x,bound _⟩

theorem observable : Measurable signal :=
  phase_meas.subtype_mk

def value (φ : ℝ → ℝ) :=
  ErgodicMean.mean (volume : Measure Torus) (fun x => φ (phase x))

def Typical (v : Circle) : Prop :=
  ∀ φ : ℝ → ℝ, Continuous φ →
    Tendsto (avg (fun n => φ (len (v * spin n)))) atTop (𝓝 (value φ))

theorem iterate (x : Torus) (n : ℕ) :
    (fun a : Torus => a + Rotation.shift)^[n] x = x + n • Rotation.shift := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,succ_nsmul,add_assoc]

theorem torus : ∀ᵐ x : Torus ∂volume, Typical (e x) := by
  filter_upwards [Empirical.regular Rotation.ergodic observable] with x hx φ c
  let f : C(Range,ℝ) := ⟨fun z => φ z, c.comp continuous_subtype_val⟩
  have h := hx f
  have eq : ErgodicMean.means (fun a : Torus => a + Rotation.shift) (f ∘ signal) x =
      avg (fun n => φ (len (e x * spin n))) := by
    unfold ErgodicMean.means
    congr 1
    funext n
    change φ (len (e ((fun a : Torus => a + Rotation.shift)^[n] x))) = _
    rw [iterate,Rotation.step]
  rw [eq] at h
  exact h

theorem typical : ∀ᵐ θ : ℝ, Typical (Circle.exp θ) := by
  filter_upwards [Rotation.lift (fun x => Typical (e x)) torus] with θ h
  rwa [Transfer.Reflection.coe] at h

theorem value_formula (φ : ℝ → ℝ) :
    value φ = (∫ x : Torus, φ (volume.real (N (e x))) ∂volume)/(2*Real.pi) := by
  have m : (volume : Measure Torus).real univ = 2*Real.pi := by
    rw [measureReal_def,AddCircle.measure_univ,ENNReal.toReal_ofReal Real.two_pi_pos.le]
  rw [value,ErgodicMean.mean,m]
  rfl

end SliceOscillations.Distribution.Angles
