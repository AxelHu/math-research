import ConditionalPowers.GPMultiplicity

/-! A small relatively open dense window can meet every address cylinder
that meets the fibre. Open windows thus admit no general equality. -/

noncomputable section
set_option maxHeartbeats 240000
namespace SliceOscillations.DenseWindows

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPExceptionalDirections FibreMeasure

variable {v : Circle} {y : ℝ}

theorem atomless (exactDim : exactSlice v y) : NoAtoms (κ v y) := by
  constructor
  intro z
  by_contra ne
  have h := mass_lower (κ v y) exactDim.1 (s := {z}) ne
  rw [dimH_singleton] at h
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr OriginalGPDarkLaw.big)).not_ge h

/-- The window may depend on y. It captures every hit word, at every
level, even when its conditional probability is arbitrarily small. -/
theorem small (exactDim : exactSlice v y) {ε : ℝ≥0∞} (pos : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ κ v y U < ε ∧
      slice v y ⊆ closure (slice v y ∩ U) ∧
      ∀ n, hit v y U n = hit v y univ n := by
  let I := (n : ℕ) × ↥(hit v y univ n)
  have witness (i : I) : ∃ z, z ∈ slice v y ∧ z ∈ cell i.2.val := by
    obtain ⟨z,⟨hz,_⟩,hc⟩ := mem_hit.mp i.2.property
    exact ⟨z,hz,hc⟩
  choose x h using witness
  haveI := atomless exactDim
  have null := (Set.countable_range x).measure_zero (κ v y)
  obtain ⟨U,sub,op,small⟩ := (Set.range x).exists_isOpen_lt_of_lt
    (μ := κ v y) ε (null.trans_lt pos)
  have hit_all (n : ℕ) : hit v y U n = hit v y univ n := by
    ext w
    constructor
    · intro hw
      obtain ⟨z,⟨hz,_⟩,hc⟩ := mem_hit.mp hw
      exact mem_hit.mpr ⟨z,⟨hz,mem_univ _⟩,hc⟩
    intro hw
    let i : I := ⟨n,w,hw⟩
    exact mem_hit.mpr ⟨x i,⟨(h i).1,sub (mem_range_self i)⟩,(h i).2⟩
  refine ⟨U,op,small,?_,hit_all⟩
  rintro _ ⟨⟨a,rfl⟩,hy⟩
  apply Metric.mem_closure_iff.mpr
  intro δ hd
  have shrink := (tendsto_nhdsWithin_iff.mp GPRecurrentDensity.shrinks).1
  obtain ⟨n,hn⟩ := (shrink.eventually (gt_mem_nhds hd)).exists
  have hc := prefix_mem (addr n a) a (fun _ => rfl)
  have hw : addr n a ∈ hit v y U n := by
    rw [hit_all]
    exact mem_hit.mpr ⟨_,⟨⟨mem_range_self _,hy⟩,mem_univ _⟩,hc⟩
  obtain ⟨z,hz,hwz⟩ := mem_hit.mp hw
  have d := (edist_le_ediam_of_mem hc hwz).trans (GPBranchCount.small (addr n a))
  rw [edist_dist] at d
  have pr : 0 ≤ GPRecurrentDensity.r n := mul_nonneg (by norm_num) (rad_pos n).le
  exact ⟨z,hz,((ENNReal.ofReal_le_ofReal_iff pr).mp d).trans_lt hn⟩

end SliceOscillations.DenseWindows
