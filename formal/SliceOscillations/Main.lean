import SliceOscillations.CommonLaw
import SliceOscillations.Maximizing
import SliceOscillations.DenseWindows
import SliceOscillations.Closure

/-! One constant for almost all angles. One good set of offsets for
all windows and all subsequences attaining the upper limit. -/

noncomputable section
set_option maxHeartbeats 930000
namespace SliceOscillations.Main

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation


open GPExceptionalDirections CommonLaw Relative

structure AtValue (v : Circle) (y : ℝ) (M : ℝ≥0∞) : Prop where
  positive : 0 < M
  finite : M ≠ ∞
  total : high v y univ = M
  exactDimension : exactSlice v y
  supported : (κ v y).support = slice v y
  critical : hausdorffMeasure (exponent-1) (slice v y) = 0
  bounds : ∀ U : Set ℂ,
    liminf (fun n => localBudget v U n y) atTop = 0 ∧
    M * κ v y (core (slice v y) U) ≤ high v y U ∧
    M * κ v y (core (slice v y) (closure (slice v y ∩ U))) ≤ high v y U ∧
    high v y U ≤ M * κ v y (closure (slice v y ∩ U))
  continuity : ∀ U : Set ℂ, κ v y (edge (slice v y) U) = 0 →
    high v y U = M * κ v y U
  panels : ∀ k (F : Finset (Word k)),
    edge (slice v y) (Panels.panel F) = ∅ ∧
    high v y (Panels.panel F) = M * κ v y (Panels.panel F)
  attain : ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (fun j => budget v (i j) y) atTop (𝓝 M)
  recover : ∀ i : ℕ → ℕ, Tendsto i atTop atTop →
    Tendsto (fun j => budget v (i j) y) atTop (𝓝 M) →
    ∀ U : Set ℂ, κ v y (edge (slice v y) U) = 0 →
      Tendsto (fun j => localBudget v U (i j) y) atTop (𝓝 (M * κ v y U)) ∧
      Tendsto (fun j => (count v y U (i j) : ℝ≥0∞) / count v y univ (i j)) atTop
        (𝓝 (κ v y U))
  openPieces : ∀ U : Set ℂ, IsOpen U → (slice v y ∩ U).Nonempty →
    dimH (slice v y ∩ U) = ENNReal.ofReal (exponent-1) ∧
    Tendsto (fun n : ℕ => Real.log (count v y U n) / n) atTop
      (𝓝 (Real.log (169/125)))
  dense : ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ U : Set ℂ, IsOpen U ∧ κ v y U < ε ∧
      slice v y ⊆ closure (slice v y ∩ U) ∧
      ∀ n, hit v y U n = hit v y univ n

theorem common :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≤ 50 ∧ ∀ᵐ θ : ℝ,
      let v := Circle.exp θ
      Typical v C ∧ ∀ᵐ y ∂volume.restrict (N v), AtValue v y (C * density v y) := by
  obtain ⟨C,pos,cap,angles⟩ := CommonLaw.typical
  refine ⟨C,pos,cap,?_⟩
  filter_upwards [angles,GPMultiplicity.typical] with θ direction d
  let v := Circle.exp θ
  refine ⟨direction,?_⟩
  filter_upwards [direction.local_law,d.2.2.2,ae_restrict_of_ae
    (GPMultiplicity.all_directions v)] with y h sliceLaw collapse
  obtain ⟨hp,law⟩ := h
  refine ⟨hp,law.finite,law.mass,sliceLaw.1,sliceLaw.2.1,sliceLaw.2.2.1,?_,
    fun _ => continuity_set law,?_,Maximizing.attain law hp,?_,?_,
    fun _ => DenseWindows.small sliceLaw.1⟩
  · intro U
    exact ⟨(collapse.2 U).1,law_lower law U,
      (law_lower law _).trans_eq (Closure.upper_limit v y U).symm,law_upper law U⟩
  · intro k F
    have sep : edge (slice v y) (Panels.panel F) = ∅ := Panels.separate F v y
    exact ⟨sep,continuity_set law (by rw [sep,measure_empty])⟩
  · intro i hi ht U null
    exact ⟨Maximizing.simultaneous law hi ht null,Maximizing.ratio law hp hi ht null⟩
  intro U op meet
  have q := sliceLaw.2.2.2 U op meet
  exact ⟨q.1,q.2.1⟩

end SliceOscillations.Main
