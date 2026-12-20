import SliceOscillations.PrefixCover
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Integration over the active prefixes costs their Bernoulli mass.
A single thickening is taken in the source, before projection. -/

noncomputable section
set_option maxHeartbeats 930000
namespace SliceOscillations.WindowIntegral

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open Envelope Branches PrefixCover GPRecurrentDensity

theorem branch_integral (v : Circle) {k : ℕ} (w : Word k) :
    ∫⁻ y, weight k * high (v * spin k) (Branches.inverse v w y) univ =
      (169 : ℝ≥0∞)⁻¹^k * intensity (v * spin k) := by
  have f := measurable_slice (v * spin k) isClosed_univ
  have g := (continuous_inverse v w).measurable
  have fm : Measurable (fun y => high (v * spin k) (Branches.inverse v w y) univ) := f.comp g
  rw [lintegral_const_mul _ fm,← lintegral_map f g,inverse_law,
    lintegral_smul_measure,smul_eq_mul,← mul_assoc,Branches.normalize]
  rfl

def probability (v : Circle) (U : Set ℂ) (A : Set ℝ) (k : ℕ) :=
  ((active v U A k).card : ℝ≥0∞) * (169 : ℝ≥0∞)⁻¹^k

theorem estimate (v : Circle) (U : Set ℂ) {A : Set ℝ} (ma : MeasurableSet A) (k : ℕ) :
    ∫⁻ y in A, high v y U ≤ probability v U A k * intensity (v * spin k) := by
  let S := active v U A k
  let g (w : Word k) (y : ℝ) := weight k * high (v * spin k) (Branches.inverse v w y) univ
  have m (w : Word k) : Measurable (g w) := measurable_const.mul
    ((measurable_slice (v * spin k) isClosed_univ).comp (continuous_inverse v w).measurable)
  have h : ∫⁻ y in A, high v y U ≤ ∫⁻ y in A, ∑ w ∈ S, g w y :=
    lintegral_mono_ae (ae_restrict_of_forall_mem ma (fun _ hy => coarse hy k))
  refine (h.trans (setLIntegral_le_lintegral _ _)).trans_eq ?_
  rw [lintegral_finset_sum S (fun w _ => m w)]
  simp only [g,branch_integral,Finset.sum_const,nsmul_eq_mul,probability,S,mul_assoc]

theorem probability_bound (v : Circle) (U : Set ℂ) (A : Set ℝ) (k : ℕ) :
    probability v U A k ≤ tiny.natural (cthickening (r k) (project v ⁻¹' A ∩ U)) := by
  let S := active v U A k
  have disjoint : Set.PairwiseDisjoint (↑S : Set (Word k)) symbolic := by
    intro w _ z _ neq
    apply Set.disjoint_left.mpr
    intro x hx hz
    exact neq (funext fun i => (hx i).symm.trans (hz i))
  have eq := measure_biUnion_finset (μ := productLaw 169) disjoint (fun w _ => symbolic_meas w)
  simp only [GaussianPins.mass,Finset.sum_const,nsmul_eq_mul] at eq
  rw [System.natural,Measure.map_apply tiny.code_continuous.measurable
    isClosed_cthickening.measurableSet]
  refine eq.ge.trans (measure_mono ?_)
  intro x hx
  obtain ⟨w,hw⟩ := mem_iUnion.mp hx
  obtain ⟨hw',hx'⟩ := mem_iUnion.mp hw
  obtain ⟨z,hz,hc⟩ := mem_active.mp hw'
  exact mem_cthickening_of_edist_le _ z _ _ hz
    ((edist_le_ediam_of_mem (prefix_mem w x hx') hc).trans (small w))

theorem monotone (v : Circle) (k : ℕ) : intensity v ≤ intensity (v * spin k) := by
  have h := estimate v univ MeasurableSet.univ k
  rw [Measure.restrict_univ] at h
  have p := (probability_bound v univ univ k).trans prob_le_one
  exact h.trans ((mul_le_mul_of_nonneg_right p (zero_le _)).trans_eq (one_mul _))

theorem closed (v : Circle) (same : ∀ k, intensity (v * spin k) = intensity v)
    {U : Set ℂ} (cu : IsClosed U) {A : Set ℝ} (ca : IsClosed A) :
    ∫⁻ y in A, high v y U ≤ intensity v * (tiny.natural.restrict U).map (project v) A := by
  have mp := (continuous_project v).measurable
  rw [Measure.map_apply mp ca.measurableSet,Measure.restrict_apply (mp ca.measurableSet)]
  have cl := (ca.preimage (continuous_project v)).inter cu
  have h := tendsto_measure_cthickening_of_isClosed (μ := tiny.natural)
    ⟨1,zero_lt_one,measure_ne_top _ _⟩ cl
  have lim := ENNReal.Tendsto.const_mul (h.comp (tendsto_nhdsWithin_iff.mp shrinks).1)
    (Or.inr (Envelope.finite v))
  refine ge_of_tendsto lim (Eventually.of_forall fun k => ?_)
  have a := estimate v U ca.measurableSet k
  rw [same,mul_comm] at a
  exact a.trans (mul_le_mul_of_nonneg_left (probability_bound v U A k) (zero_le _))

end SliceOscillations.WindowIntegral
