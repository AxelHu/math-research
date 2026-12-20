import SliceOscillations.Distribution.Moments
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.L2Space

/-! Translation is continuous in L² even when the length function
has jumps. The covariance therefore gives a continuous function on
the angle torus. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Correlation

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Angles Statistics
open scoped RealInnerProductSpace

def centered (x : Torus) := phase x - value id

def cov (z : Torus) :=
  ErgodicMean.mean (volume : Measure Torus) (fun x => centered x * centered (x+z))

theorem bounded (x : Torus) : ‖centered x‖ ≤ 25 := by
  have m : value id ≤ 25 :=
    Statistics.strict.le.trans (cap_le (ae_of_all _ fun x => (Angles.bound (e x)).2))
  have b : phase x ≤ 25 := (Angles.bound _).2
  rw [centered,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [Statistics.nonneg x,Statistics.pos]

theorem measurable : Measurable centered := phase_meas.sub measurable_const

theorem square : MemLp centered 2 volume :=
  MemLp.of_bound measurable.aestronglyMeasurable 25 (ae_of_all _ bounded)

def vector : Lp ℝ 2 (volume : Measure Torus) := square.toLp centered

def translate (z : Torus) : C(Torus,Torus) := ⟨fun x => x+z,continuous_id.add continuous_const⟩

theorem preserving (z : Torus) : MeasurePreserving (translate z) volume volume :=
  measurePreserving_add_right volume z

def moved (z : Torus) := Lp.compMeasurePreserving (translate z) (preserving z) vector

theorem continuous_moved : Continuous moved := by
  have t : Continuous translate :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.add continuous_fst)
  exact (continuous_const (y := vector)).compMeasurePreservingLp t preserving (by norm_num)

theorem inner (z : Torus) :
    cov z = ⟪vector, moved z⟫ / (volume : Measure Torus).real univ := by
  have f : vector =ᵐ[volume] centered := square.coeFn_toLp
  have a : moved z =ᵐ[volume] vector ∘ translate z :=
    Lp.coeFn_compMeasurePreserving vector (preserving z)
  have b : vector ∘ translate z =ᵐ[volume] centered ∘ translate z :=
    (preserving z).quasiMeasurePreserving.ae (p := fun x => vector x = centered x) f
  rw [cov,ErgodicMean.mean,L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [f,a.trans b] with x h k
  rw [h,k]
  exact mul_comm _ _

theorem continuous : Continuous cov := by
  have f : cov = (fun z => ⟪vector,moved z⟫ / (volume : Measure Torus).real univ) :=
    funext inner
  rw [f]
  exact (continuous_const.inner continuous_moved).div_const _

theorem positive : 0 < cov 0 := by
  simpa only [cov,ErgodicMean.mean,centered,add_zero,Angles.value,sq] using Moments.variance

end SliceOscillations.Distribution.Correlation
