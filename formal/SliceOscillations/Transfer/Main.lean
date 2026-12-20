import SliceOscillations.Transfer.AllMarks
import SliceOscillations.Transfer.Hits

/-! Real-angle statements. The marks are evaluated at every inverse
offset, including those outside the actual tail support. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Main

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Affine Words Marks Averages.Maximal Averages.Offsets

def excess (g : Space → ℝ) (θ y : ℝ) (n : ℕ) :=
  |(125/169:ℝ)^n * (∑ w : Word n,
    g (turn (θ : Torus) n, Averages.OffsetCount.address (Circle.exp θ) y w)) -
      density (Circle.exp θ) y * ∫ t : ℝ, g (turn (θ : Torus) n, t) ∂volume|

theorem reading (g : Space → ℝ) (θ y : ℝ) :
    Closure.discrepancy (deviation g) ((θ : Torus),y) = avg (excess g θ y) := by
  unfold Closure.discrepancy
  congr 1
  funext n
  simp only [deviation,excess,formula,takeWord,Tests.inverse,Reflection.coe,total]
  rw [mul_comm _ (density _ _)]

theorem marked {g : Space → ℝ} (i : Integrable g area) :
    ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume, Tendsto (avg (excess g θ y)) atTop (𝓝 0) := by
  filter_upwards [Rotation.lift (fun x => ∀ᵐ y ∂volume,
    Tendsto (Closure.discrepancy (deviation g) (x,y)) atTop (𝓝 0))
      (AllMarks.all i)] with θ h
  filter_upwards [h] with y hy
  rwa [reading] at hy

theorem on_line {g : ℝ → ℝ} (i : Integrable g volume) :
    ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume, Tendsto (avg (fun n =>
      |(125/169:ℝ)^n * (∑ w : Word n, g (Averages.OffsetCount.address (Circle.exp θ) y w)) -
        density (Circle.exp θ) y * ∫ t, g t ∂volume|)) atTop (𝓝 0) :=
  marked (g := fun z => g z.2) (i.comp_snd _)

theorem windows {A : Set Space} (m : MeasurableSet A) (f : area A ≠ ∞) :
    ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume,
      Tendsto (avg (fun n =>
        |(125/169:ℝ)^n * (∑ w : Word n, Hopf.ind A
            (turn (θ : Torus) n,Averages.OffsetCount.address (Circle.exp θ) y w)) -
          density (Circle.exp θ) y * volume.real (Prod.mk (turn (θ : Torus) n) ⁻¹' A)|))
        atTop (𝓝 0) := by
  have a := marked (Hopf.integrable_ind m f)
  unfold excess at a
  simp_rw [Sections.slice_integral m] at a
  exact a

end SliceOscillations.Transfer.Main
