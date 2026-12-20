import SliceOscillations.Transfer.IntegralMarks

/-! All representatives of a fixed L¹ class satisfy the same conclusion.
The exceptional set may depend on the representative. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.AllMarks

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Affine Words Marks

variable {f g : Space → ℝ}

theorem words_ae (e : f =ᵐ[area] g) : ∀ᵐ z ∂area, ∀ n, S n f z = S n g z := by
  refine ae_all_iff.mpr fun n => ?_
  have many : ∀ᵐ z ∂area, ∀ w : Word n, f (takeWord w z) = g (takeWord w z) := by
    refine ae_all_iff.mpr fun w => ?_
    refine ae_of_ae_map (continuous_word w).measurable.aemeasurable
      (p := fun z => f z = g z) ?_
    rw [change_variables]
    exact ae_smul_measure e _
  filter_upwards [many] with z h
  rw [formula,formula]
  exact congrArg ((125/169 : ℝ)^n * ·) (Finset.sum_congr rfl fun w _ => h w)

theorem angular_ae (e : f =ᵐ[area] g) : ∀ᵐ x : Torus ∂volume, ∀ n,
    total f (turn x n) = total g (turn x n) := by
  have h : ∀ᵐ x : Torus ∂volume, total f x = total g x := by
    filter_upwards [ae_ae_of_ae_prod e] with x hx using integral_congr_ae hx
  refine ae_all_iff.mpr fun n => ?_
  exact (measurePreserving_add_right volume (n • Rotation.shift)).quasiMeasurePreserving.ae
    (p := fun a => total f a = total g a) h

theorem invariant (e : f =ᵐ[area] g) :
    ∀ᵐ x : Torus ∂volume, ∀ᵐ y ∂volume,
      Closure.discrepancy (deviation f) (x,y) = Closure.discrepancy (deviation g) (x,y) := by
  filter_upwards [ae_ae_of_ae_prod (words_ae e),angular_ae e] with x b c
  filter_upwards [b] with y hy
  unfold Closure.discrepancy
  congr 1
  funext n
  simp only [deviation,hy n,c n]

theorem all (i : Integrable g area) :
    ∀ᵐ x : Torus ∂volume, ∀ᵐ y ∂volume,
      Tendsto (Closure.discrepancy (deviation g) (x,y)) atTop (𝓝 0) := by
  let g' := i.aestronglyMeasurable.mk g
  have equiv : g =ᵐ[area] g' := i.aestronglyMeasurable.ae_eq_mk
  have mg : Measurable g' := i.aestronglyMeasurable.measurable_mk
  have j : Integrable g' area := i.congr equiv
  filter_upwards [IntegralMarks.transfer mg j,invariant equiv] with x a b
  filter_upwards [a,b] with y h hy
  rwa [hy]

end SliceOscillations.Transfer.AllMarks
