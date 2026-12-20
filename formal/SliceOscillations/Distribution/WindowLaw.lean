import SliceOscillations.Distribution.Windows
import SliceOscillations.Distribution.CountLaw

/-! The angular orbit supplies every finite-dimensional joint law
of the moving lengths. A single full set works for all tuples of lags,
including a retained direction coordinate. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.WindowLaw

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Angles Averages.Maximal

local instance circleMeas : MeasurableSpace Circle := borel Circle
local instance circleBorel : BorelSpace Circle := ⟨rfl⟩

variable {d : ℕ}

def directions (v : Circle) (n : ℕ) := v * spin n

def lengths (v : Circle) (n : ℕ) := len (directions v n)

def data (l : Fin d → ℕ) (x : Torus) : Circle × (Fin d → Angles.Range) :=
  (e x, fun j => signal (x + l j • Rotation.shift))

theorem observable (l : Fin d → ℕ) : Measurable (data l) :=
  e.continuous.measurable.prodMk (measurable_pi_lambda _ fun _ =>
    Angles.observable.comp (measurable_id.add measurable_const))

def view (z : Circle × (Fin d → Angles.Range)) : Circle × (Fin d → ℝ) :=
  (z.1,fun j => z.2 j)

theorem continuous_view : Continuous (view (d := d)) :=
  continuous_fst.prodMk (continuous_pi fun j =>
    continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))

def joint (l : Fin d → ℕ) (φ : Circle × (Fin d → ℝ) → ℝ) :=
  ErgodicMean.mean (volume : Measure Torus) (fun x => φ (e x,fun j => len (e x * spin (l j))))

def Law (v : Circle) (a : ℕ → ℝ) :=
  ∀ (d : ℕ) (l : Fin d → ℕ) (φ : Circle × (Fin d → ℝ) → ℝ), Continuous φ →
    Tendsto (avg (fun n => φ (Windows.read l (directions v) a n))) atTop (𝓝 (joint l φ))

theorem identity (l : Fin d → ℕ) (x : Torus) :
    view (data l x) = (e x,fun j => len (e x * spin (l j))) := by
  refine Prod.ext rfl (funext fun j => ?_)
  change phase (x + l j • Rotation.shift) = _
  rw [phase,Rotation.step]

theorem along (l : Fin d → ℕ) (x : Torus) (n : ℕ) :
    view (data l ((fun a : Torus => a + Rotation.shift)^[n] x)) =
      Windows.read l (directions (e x)) (lengths (e x)) n := by
  rw [identity,Angles.iterate,Rotation.step]
  refine Prod.ext rfl (funext fun j => ?_)
  change len (e x * spin n * spin (l j)) = len (e x * spin (n+l j))
  rw [spin_add,mul_assoc]

theorem torus : ∀ᵐ x : Torus, Law (e x) (lengths (e x)) := by
  have many : ∀ᵐ x : Torus, ∀ d : ℕ, ∀ l : Fin d → ℕ,
      ∀ f : C(Circle × (Fin d → Angles.Range),ℝ),
      Tendsto (ErgodicMean.means (fun a : Torus => a + Rotation.shift) (f ∘ data l) x)
        atTop (𝓝 (ErgodicMean.mean (volume : Measure Torus) (f ∘ data l))) :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun l =>
      Empirical.regular Rotation.ergodic (observable l)
  filter_upwards [many] with x hx d l φ c
  let f : C(Circle × (Fin d → Angles.Range),ℝ) := ⟨φ ∘ view,c.comp continuous_view⟩
  have h := hx d l f
  have mean : ErgodicMean.mean (volume : Measure Torus) (f ∘ data l) = joint l φ := by
    have eq : f ∘ data l = (fun y => φ (e y,fun j => len (e y * spin (l j)))) :=
      funext fun y => congrArg φ (identity l y)
    exact congrArg (ErgodicMean.mean volume) eq
  rw [mean] at h
  have a : ErgodicMean.means (fun b : Torus => b + Rotation.shift) (f ∘ data l) x =
      avg (fun n => φ (Windows.read l (directions (e x)) (lengths (e x)) n)) :=
    congrArg avg (funext fun n => congrArg φ (along l x n))
  rwa [← a]

theorem real : ∀ᵐ θ : ℝ, Law (Circle.exp θ) (lengths (Circle.exp θ)) := by
  filter_upwards [Rotation.lift (fun x => Law (e x) (lengths (e x))) torus] with θ h
  rwa [Transfer.Reflection.coe] at h

end SliceOscillations.Distribution.WindowLaw
