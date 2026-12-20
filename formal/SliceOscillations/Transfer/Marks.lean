import SliceOscillations.Transfer.Compact

/-! Integrable angle-dependent marks on the full product. The dense
class has finite mass on each fibre and converges at every observation
satisfying the all-interval law. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Marks

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Affine Words Sections Tests Averages.Offsets

def fibre (g : Space → ℝ) (x : Torus) := fun y : ℝ => g (x,y)
def total (g : Space → ℝ) (x : Torus) := ∫ y, g (x,y) ∂volume

def deviation (g : Space → ℝ) (n : ℕ) (z : Space) :=
  S n g z - total g (turn z.1 n) * density (e z.1) z.2

structure Elementary (g : Space → ℝ) : Prop where
  measurable : Measurable g
  integrable : Integrable g area
  sections : ∀ x, Integrable (fibre g x) volume
  limit : ∀ z, Good z → Tendsto (fun n => deviation g n z) atTop (𝓝 0)

variable {f g : Space → ℝ}

theorem total_add {x : Torus} (i : Integrable (fibre f x) volume)
    (j : Integrable (fibre g x) volume) : total (f+g) x = total f x + total g x :=
  integral_add i j

theorem total_sub {x : Torus} (i : Integrable (fibre f x) volume)
    (j : Integrable (fibre g x) volume) : total (f-g) x = total f x - total g x :=
  integral_sub i j

theorem add (a : Elementary f) (b : Elementary g) : Elementary (f+g) := by
  refine ⟨a.measurable.add b.measurable,a.integrable.add b.integrable,
    fun x => (a.sections x).add (b.sections x),?_⟩
  intro z h
  have t := (a.limit z h).add (b.limit z h)
  rw [add_zero] at t
  refine t.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  unfold deviation
  rw [map_add,Pi.add_apply,total_add (a.sections _) (b.sections _)]
  ring

theorem model_limit {A : Set Space} (c : IsCompact A) (m : Model A) {z : Space} (h : Good z) :
    Tendsto (fun n => Compact.score A n z) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) (Compact.cost_limit m h (Compact.cap A))
  rw [Real.norm_eq_abs]
  exact Compact.leftover c n z

theorem model {A : Set Space} (c : IsCompact A) (m : Model A) (a : ℝ) :
    Elementary (A.indicator (fun _ => a)) := by
  refine ⟨measurable_const.indicator c.measurableSet,
    (integrableOn_const c.measure_lt_top.ne).integrable_indicator c.measurableSet,?_,?_⟩
  · intro x
    change Integrable ((Prod.mk x ⁻¹' A).indicator (fun _ => a)) volume
    exact (integrableOn_const (section_finite c x)).integrable_indicator
      (measurable_prodMk_left c.measurableSet)
  intro z h
  have t := (model_limit c m h).const_mul a
  rw [mul_zero] at t
  refine t.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  have eq : A.indicator (fun _ => a) = a • Hopf.ind A := by
    funext x
    by_cases b : x ∈ A <;> simp [Hopf.ind,b]
  have width_eq (x : Torus) : total (a • Hopf.ind A) x = a * width A x := by
    simp only [total,Pi.smul_apply,smul_eq_mul,integral_const_mul,slice_integral c.measurableSet]
  rw [eq,deviation,map_smul,Pi.smul_apply,smul_eq_mul,width_eq,Compact.score]
  ring

end SliceOscillations.Transfer.Marks
