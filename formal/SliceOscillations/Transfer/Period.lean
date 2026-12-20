import SliceOscillations.Transfer.Reflection
import SliceOscillations.Transfer.Compact

/-! Use the two half-turns to transfer to the full angle torus and back
to real angles. Every fixed compact incidence graph gives an absolute
Cesàro estimate at almost every direction and offset. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Period

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Real Affine Averages Intervals Reflection Tests

def regular (v : Circle) : Prop := ∀ᵐ y ∂volume, Law v y

theorem one_turn :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 (0+2*π)), regular (Circle.exp θ) := by
  rw [zero_add,← Ioc_union_Ioc_eq_Ioc pi_pos.le (by linarith [pi_pos] : π ≤ 2*π)]
  refine (ae_restrict_union_iff _ _ _).mpr ⟨Intervals.all,?_⟩
  have h : ∀ᵐ θ : ℝ, θ ∈ Ioc 0 π → regular (Circle.exp θ) :=
    (ae_restrict_iff' measurableSet_Ioc).mp Intervals.all
  have mp := measurePreserving_add_right volume (-π)
  refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
  filter_upwards [mp.quasiMeasurePreserving.ae h] with θ a hθ
  have good : regular (Circle.exp (θ + -π)) :=
    a (show θ + -π ∈ Ioc 0 π from ⟨by linarith [hθ.1],by linarith [hθ.2]⟩)
  have b := opposite (phase (θ + -π)) good
  simpa using b

theorem torus : ∀ᵐ x : Torus ∂volume, regular (e x) := by
  let p := AddCircle.equivIoc (2*π) 0
  have mp : MeasurePreserving (fun x : Torus => (p x).val)
      volume (volume.restrict (Ioc 0 (0+2*π))) :=
    (measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc (2*π))
  filter_upwards [mp.quasiMeasurePreserving.ae one_turn] with x h
  have eq : ((p x).val : Torus) = x := p.symm_apply_apply x
  change regular (Circle.exp (p x).val) at h
  rwa [← Reflection.coe,eq] at h

theorem all : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume, Law (Circle.exp θ) y := by
  filter_upwards [Rotation.lift (fun x => regular (e x)) torus] with θ h
  rwa [Reflection.coe] at h

theorem angles {K : Set Space} (c : IsCompact K) :
    ∀ᵐ x : Torus ∂volume, ∀ᵐ y ∂volume,
      Tendsto (Closure.discrepancy (Compact.score K) (x,y)) atTop (𝓝 0) := by
  filter_upwards [ae_ae_of_ae_prod (Compact.all c),torus] with x h t
  filter_upwards [h,show ∀ᵐ y ∂volume, Law (e x) y from t] with y a b using a b

end SliceOscillations.Transfer.Period
