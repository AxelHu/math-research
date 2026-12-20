import SliceOscillations.ContinuousTesting
import Mathlib.Topology.UrysohnsLemma

/-! Every finite weak subsequential limit of the normalized
representative measures is dominated by the same conditional measure. -/

noncomputable section
set_option maxHeartbeats 250000
namespace SliceOscillations.WeakDomination

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open RepresentativeCells PanelSums PanelExcess ContinuousPanels Main

theorem integrable_unit (μ : Measure ℂ) [IsFiniteMeasure μ] {φ : ℂ → ℝ}
    (h : Continuous φ) (unit : ∀ z, φ z ∈ Icc 0 1) : Integrable φ μ := by
  refine (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable ?_
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (unit z).1]
  exact (unit z).2

theorem compare {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : ℂ → ℝ, Continuous φ → (∀ z, φ z ∈ Icc 0 1) →
      (∫ z, φ z ∂μ) ≤ ∫ z, φ z ∂ν) : μ ≤ ν := by
  refine Measure.le_iff.mpr fun A ma => ?_
  rw [ma.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun sub => iSup_le fun cp => ?_
  by_contra! bad
  obtain ⟨U,au,op,small⟩ := A.exists_isOpen_lt_of_lt (μ := ν) (μ K) bad
  have dis : Disjoint Uᶜ K := Set.disjoint_left.mpr fun _ hu hk => hu (au (sub hk))
  obtain ⟨f,zero,one,unit⟩ := exists_continuous_zero_one_of_isClosed op.isClosed_compl cp.isClosed dis
  have left : μ.real K ≤ ∫ z, f z ∂μ := by
    have hc : K.indicator (fun _ => (1:ℝ)) ≤ (fun z => f z) := by
      intro z
      by_cases hz : z ∈ K
      · rw [Set.indicator_of_mem hz]
        exact (one hz).ge
      rw [Set.indicator_of_notMem hz]
      exact (unit z).1
    have q := integral_mono ((integrable_const _).indicator cp.measurableSet)
      (integrable_unit μ f.continuous unit) hc
    simpa only [integral_indicator cp.measurableSet,setIntegral_const,smul_eq_mul,mul_one] using q
  have right : (∫ z, f z ∂ν) ≤ ν.real U := by
    have hc : (fun z => f z) ≤ U.indicator (fun _ => (1:ℝ)) := by
      intro z
      by_cases hz : z ∈ U
      · rw [Set.indicator_of_mem hz]
        exact (unit z).2
      rw [Set.indicator_of_notMem hz]
      exact (zero hz).le
    have q := integral_mono (integrable_unit ν f.continuous unit)
      ((integrable_const _).indicator op.measurableSet) hc
    simpa only [integral_indicator op.measurableSet,setIntegral_const,smul_eq_mul,mul_one] using q
  have cmp := left.trans ((h f f.continuous unit).trans right)
  exact small.not_ge ((ENNReal.toReal_le_toReal (measure_ne_top μ K)
    (measure_ne_top ν U)).mp cmp)

variable {v : Circle} {y : ℝ} {M : ℝ≥0∞}

theorem dominated (law : AtValue v y M) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : (j : ℕ) → Word (i j) → ℂ} (hx : ∀ j, Representatives v y (x j))
    {ν : Measure ℂ} [IsFiniteMeasure ν]
    (weak : ∀ φ : ℂ → ℝ, Continuous φ → (∀ z, φ z ∈ Icc 0 1) →
      Tendsto (fun j => evaluate v y (x j) φ) atTop (𝓝 (∫ z, φ z ∂ν))) :
    ν ≤ M • κ v y := by
  haveI : IsFiniteMeasure (M • κ v y) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact law.finite.lt_top
  refine compare fun φ h c => ?_
  rw [integral_smul_measure,smul_eq_mul]
  by_contra! bad
  obtain ⟨b,hb,sm⟩ := exists_between bad
  have pos : 0 < b - M.toReal * (∫ z, φ z ∂κ v y) := sub_pos.mpr hb
  have bound := ContinuousTesting.upper law (φ := φ) ⟨h.measurable,h.continuousOn⟩
    (fun z _ => (c z).1) pos
  apply sm.not_ge
  refine le_of_tendsto (weak φ h c) ?_
  filter_upwards [hi.eventually bound] with j u
  linarith [u (x j) (hx j)]

end SliceOscillations.WeakDomination
