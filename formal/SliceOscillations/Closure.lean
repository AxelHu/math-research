import SliceOscillations.Panels

/-! Membership in a source cylinder is locally constant in the fibre.
Replacing any window by the relative closure of its trace preserves
the entire hit set, at every level. -/

noncomputable section
set_option maxHeartbeats 930000
namespace SliceOscillations.Closure

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation


theorem hits (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) :
    hit v y U n = hit v y (closure (slice v y ∩ U)) n := by
  classical
  ext w
  constructor
  · intro h
    obtain ⟨z,⟨hz,hu⟩,hc⟩ := mem_hit.mp h
    exact mem_hit.mpr ⟨z,⟨hz,subset_closure ⟨hz,hu⟩⟩,hc⟩
  intro h
  obtain ⟨z,⟨hz,hu⟩,hc⟩ := mem_hit.mp h
  by_contra no
  have eq : Panels.panel {w} = cell w := by simp [Panels.panel]
  have sep := Panels.separate {w} v y
  rw [eq] at sep
  have sub : slice v y ∩ U ⊆ slice v y ∩ (cell w)ᶜ :=
    fun x hx => ⟨hx.1,fun c => no (mem_hit.mpr ⟨x,hx,c⟩)⟩
  have bad : z ∈ closure (slice v y ∩ cell w) ∩ closure (slice v y ∩ (cell w)ᶜ) :=
    ⟨subset_closure ⟨hz,hc⟩,closure_mono sub hu⟩
  rw [sep] at bad
  exact bad

theorem counts (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) :
    count v y U n = count v y (closure (slice v y ∩ U)) n :=
  congrArg Finset.card (hits v y U n)

theorem upper_limit (v : Circle) (y : ℝ) (U : Set ℂ) :
    high v y U = high v y (closure (slice v y ∩ U)) := by
  unfold GPCountOscillation.high localBudget
  simp only [counts v y U]

end SliceOscillations.Closure
