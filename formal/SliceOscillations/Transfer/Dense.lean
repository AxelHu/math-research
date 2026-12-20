import SliceOscillations.Transfer.Marks
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Finite unions of angle-offset rectangles approximate every indicator
of finite area in L¹. This gives a dense class of convergent marks. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Dense

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Affine Marks
open scoped symmDiff

theorem near {A : Set Space} (m : MeasurableSet A) (f : area A ≠ ∞)
    {η : ℝ≥0} (p : 0 < η) :
    ∃ U, IsCompact U ∧ Tests.Model U ∧ area (U ∆ A) ≤ η := by
  have p' : 0 < (η:ℝ)/2 := half_pos (by exact_mod_cast p)
  obtain ⟨K,sub,c,small⟩ := m.exists_isCompact_diff_lt f (ENNReal.ofReal_pos.mpr p').ne'
  obtain ⟨J,B,b,lower,low⟩ := Cover.cover c p'
  let U := ⋃ i ∈ J, B i
  have u : IsCompact U := Cover.compact_union J B b
  refine ⟨U,u,Unions.finite J B b,?_⟩
  have inc : U ∆ A ⊆ (U \ K) ∪ (A \ K) := by
    change K ⊆ U at lower
    rw [Set.symmDiff_def]
    exact union_subset_union (diff_subset_diff_right sub) (diff_subset_diff_right lower)
  have a : area (U ∆ A) ≤ area (U \ K) + area (A \ K) :=
    (measure_mono inc).trans (measure_union_le _ _)
  have lt : area (U \ K) ≤ ENNReal.ofReal ((η:ℝ)/2) := by
    rw [← ofReal_measureReal (measure_ne_top_of_subset diff_subset u.measure_lt_top.ne)]
    exact ENNReal.ofReal_le_ofReal low.le
  refine a.trans ((add_le_add lt small.le).trans_eq ?_)
  rw [← ENNReal.ofReal_add p'.le p'.le,add_halves,ENNReal.ofReal_coe_nnreal]

theorem approximation (a : ℝ) {A : Set Space} (m : MeasurableSet A) (f : area A < ∞)
    {ε : ℝ≥0∞} (p : ε ≠ 0) :
    ∃ g, eLpNorm (g - A.indicator (fun _ => a)) 1 area ≤ ε ∧ Elementary g := by
  obtain ⟨η,hη,control⟩ := exists_eLpNorm_indicator_le (μ := area) ENNReal.one_ne_top a p
  obtain ⟨U,c,u,b⟩ := near m f.ne hη
  refine ⟨U.indicator (fun _ => a),?_,Marks.model c u a⟩
  rw [eLpNorm_indicator_sub_indicator]
  exact control _ b

theorem dense {g : Space → ℝ} (i : Integrable g area) {ε : ℝ} (p : 0 < ε) :
    ∃ h, (∫ z, |g z - h z| ∂area) ≤ ε ∧ Elementary h := by
  obtain ⟨h,small,elem⟩ := (memLp_one_iff_integrable.mpr i).induction_dense
    ENNReal.one_ne_top Elementary (fun a _ => approximation a) (fun _ _ => Marks.add)
    (fun _ e => e.integrable.aestronglyMeasurable) (ENNReal.ofReal_pos.mpr p).ne'
  refine ⟨h,?_,elem⟩
  rw [eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm (i.sub elem.integrable),
    ENNReal.ofReal_le_ofReal_iff p.le] at small
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using small

end SliceOscillations.Transfer.Dense
