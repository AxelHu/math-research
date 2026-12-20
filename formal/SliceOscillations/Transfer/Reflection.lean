import SliceOscillations.Transfer.Tests

/-! Reflection upgrades the full-measure offset law on a half-circle
to the entire period. Both the inverse address and the observed scalar
coordinate change sign. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Reflection

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Averages Offsets Intervals
open Real

theorem project_neg {v u : Circle} (h : (u:ℂ) = -(v:ℂ)) (z : ℂ) :
    project u z = - project v z := by
  rw [project,project,h,neg_mul,Complex.neg_re]

theorem sigma_neg {v u : Circle} (h : (u:ℂ) = -(v:ℂ)) :
    sigma u = (sigma v).map Neg.neg := by
  rw [sigma,sigma,tiny.projected_law,tiny.projected_law,Measure.map_map measurable_neg
    ((continuous_project _).comp tiny.code_continuous).measurable]
  exact congrArg (fun f => (productLaw 169).map f) (funext fun x => project_neg h (tiny.code x))

theorem density_neg {v u : Circle} (h : (u:ℂ) = -(v:ℂ)) :
    ∀ᵐ y ∂volume, density u (-y) = density v y := by
  have a := (measurableEmbedding_neg (α := ℝ)).rnDeriv_map (sigma v) volume
  rw [Measure.map_neg_eq_self (volume : Measure ℝ),← sigma_neg h] at a
  filter_upwards [a] with y b using congrArg ENNReal.toReal b

theorem interval_neg {v u : Circle} (h : (u:ℂ) = -(v:ℂ)) (y l r : ℝ) :
    interval u (-y) l r = interval v y (-r) (-l) := by
  funext n
  unfold interval OffsetCount.mass
  congr 3
  ext w
  rw [selected_iff,selected_iff,OffsetCount.address,OffsetCount.address,
    OffsetCount.base,OffsetCount.base,project_neg h,neg_sub_neg,
    show project v (tiny.wordMap n w 0) - y = -(y - project v (tiny.wordMap n w 0)) by ring,
    neg_div]
  simp only [mem_Icc,le_neg,neg_le]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem opposite {v u : Circle} (h : (u:ℂ) = -(v:ℂ)) (a : ∀ᵐ y ∂volume, Law v y) :
    ∀ᵐ y ∂volume, Law u y := by
  have good : ∀ᵐ y ∂volume, Law u (-y) := by
    filter_upwards [a,density_neg h] with y hy e l r p
    rw [interval_neg h,e,show r - l = -l - -r by ring]
    exact hy _ _ (neg_le_neg p)
  have mp := Measure.measurePreserving_neg (volume : Measure ℝ)
  filter_upwards [mp.quasiMeasurePreserving.ae good] with y h'
  simpa using h'

theorem coe (θ : ℝ) : e (θ : Torus) = Circle.exp θ := by
  unfold e
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,
    div_self (by positivity : 2*π ≠ 0),one_mul]

theorem phase (θ : ℝ) : (Circle.exp (θ + π) : ℂ) = -(Circle.exp θ : ℂ) := by
  rw [Circle.exp_add,Circle.coe_mul,Circle.coe_exp π,Complex.exp_pi_mul_I,mul_neg_one]

end SliceOscillations.Transfer.Reflection
