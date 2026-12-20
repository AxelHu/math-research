import SliceOscillations.Scalars.Bernoulli
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! A jointly measurable reciprocal density of projection length with
respect to the projected probability. It is needed only to measure truncation errors. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Kernels

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open ProbabilityTheory

def length : Kernel Torus ℝ where
  toFun x := volume.restrict (N (e x))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S m => ?_
    have hs : MeasurableSet (Prod.snd ⁻¹' S ∩ Transfer.Graph.graph) :=
      (measurable_snd m).inter Transfer.Graph.compact.measurableSet
    simp only [Measure.restrict_apply m]
    exact measurable_measure_prodMk_left hs

def projected : Kernel Torus ℝ where
  toFun x := sigma (e x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S m => ?_
    have c : Continuous (fun z : Torus × GPWords.Stream => obs (e z.1) z.2) :=
      Complex.continuous_re.comp
        ((continuous_subtype_val.comp (e.continuous.comp continuous_fst)).mul
        (tiny.code_continuous.comp continuous_snd))
    simp only [Bernoulli.projected,Measure.map_apply (Bernoulli.observation _) m]
    exact measurable_measure_prodMk_left (c.measurable m)

theorem length_apply (x : Torus) : length x = volume.restrict (N (e x)) := rfl
theorem projected_apply (x : Torus) : projected x = sigma (e x) := rfl

instance finite : IsFiniteKernel length := by
  refine ⟨25,by norm_num,fun x => ?_⟩
  rw [length_apply,Measure.restrict_apply_univ]
  exact N_length _

instance markov : IsMarkovKernel projected :=
  ⟨fun x => by rw [projected_apply]; infer_instance⟩

def reciprocal (x : Torus) (y : ℝ) := ((length x).rnDeriv (projected x) y).toReal

theorem nonnegative (x : Torus) (y : ℝ) : 0 ≤ reciprocal x y := ENNReal.toReal_nonneg

theorem measurable (x : Torus) : Measurable (reciprocal x) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem integrable (x : Torus) : Integrable (reciprocal x) (projected x) := by
  rw [← integrableOn_univ]
  exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top (length x) univ)

def tail (j : ℕ) (x : Torus) :=
  ∫ y, max (reciprocal x y - (j:ℝ)) 0 ∂projected x

theorem measurable_tail (j : ℕ) : Measurable (tail j) := by
  have m := (Kernel.measurable_rnDeriv length projected).ennreal_toReal
  have h : Measurable (fun z : Torus × ℝ =>
      max (((length.rnDeriv projected z.1 z.2).toReal) - (j:ℝ)) 0) :=
    (m.sub measurable_const).max measurable_const
  let f (x : Torus) := ∫ y, max (((length.rnDeriv projected x y).toReal) - (j:ℝ)) 0 ∂projected x
  have u : Measurable f :=
    (h.stronglyMeasurable.integral_kernel_prod_right' (κ := projected)).measurable
  suffices f = tail j from this ▸ u
  funext x
  refine integral_congr_ae ?_
  have a : length.rnDeriv projected x =ᵐ[projected x] (length x).rnDeriv (projected x) :=
    Kernel.rnDeriv_eq_rnDeriv_measure
  filter_upwards [a] with y u
  simp only [reciprocal,u]

end SliceOscillations.Scalars.Kernels
