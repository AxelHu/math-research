import SliceOscillations.Paths.Endpoints

/-! Almost every nonzero graph record and its zero partner have a common
subsequential limit but their current-coordinate gap has strictly positive
mean and reaches the essential maximum in the limit superior. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Separation

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution Visits.HighCounts Statistics Averages.Maximal

theorem late {z : Torus} (h : Angles.Typical (e z))
    {δ : ℝ} (p : δ < topLength) :
    ∃ᶠ n : ℕ in atTop, δ ≤ (Tracks.graph z).2 n := by
  let g (n : ℕ) := ramp δ ((Tracks.graph z).2 n)
  have t : Tendsto (avg g) atTop (𝓝 (Angles.value (ramp δ))) := by
    simpa only [g,Tracks.graph,Angles.phase,turn,Rotation.step] using
      h _ (Visits.HighCounts.continuous δ)
  intro r
  obtain ⟨k,a⟩ := eventually_atTop.mp r
  have l (j : ℕ) : g (j+k) = 0 := by
    have w := (lt_of_not_ge (a (j+k) (Nat.le_add_left _ _))).le
    unfold g
    rw [ramp,max_eq_left (sub_nonpos.mpr w),min_eq_right zero_le_one]
  have b : Tendsto (avg g) atTop (𝓝 0) := by
    refine (Shift.iff g k 0).mp ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    simp only [avg,l,Finset.sum_const_zero,mul_zero]
  exact (positive p).ne' (tendsto_nhds_unique t b)

theorem vanishes {p : Space} (h : Order.Under p) :
    liminf p.2 atTop = 0 := by
  obtain ⟨s,b,l⟩ := Fibres.together p.1 0
  have t : Tendsto (fun n => p.2 (s n)) atTop (𝓝 0) :=
    ((continuous_apply 0).comp continuous_snd).continuousAt.tendsto.comp (l _ h rfl)
  have low : atTop.IsBoundedUnder (· ≥ ·) p.2 := isBoundedUnder_of_eventually_ge (a := 0)
    (Eventually.of_forall fun n => (h n).1)
  have high : atTop.IsCoboundedUnder (· ≥ ·) p.2 := isCoboundedUnder_ge_of_le _
    fun n => (h n).2.trans (Angles.bound _).2
  refine le_antisymm ?_ (le_liminf_of_le high (Eventually.of_forall fun n => (h n).1))
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε q
  refine liminf_le_of_frequently_le ?_ low
  intro a
  obtain ⟨_,u,v⟩ := ((b.eventually a).and (t.eventually (gt_mem_nhds q))).exists
  exact u v.le

theorem maximum : ∀ᵐ z : Torus, limsup (Tracks.graph z).2 atTop = topLength := by
  have w : ∀ᵐ z : Torus, ∀ n : ℕ, Angles.phase (turn n z) ≤ topLength :=
    ae_all_iff.mpr fun n =>
      (measurePreserving_add_right volume (n • Rotation.shift)).quasiMeasurePreserving.ae
        (p := fun u => Angles.phase u ≤ topLength) ae_cap
  filter_upwards [Angles.torus,w] with z a b
  have low : atTop.IsCoboundedUnder (· ≤ ·) (Tracks.graph z).2 :=
    isCoboundedUnder_le_of_le _ fun _ => Statistics.nonneg _
  have high : atTop.IsBoundedUnder (· ≤ ·) (Tracks.graph z).2 :=
    isBoundedUnder_of_eventually_le (a := topLength) (Eventually.of_forall b)
  exact le_antisymm (limsup_le_of_le low (Eventually.of_forall b))
    ((le_limsup_iff' low high).mpr fun _ => late a)

theorem average : ∀ᵐ z : Torus, Tendsto (avg (Tracks.graph z).2) atTop
    (𝓝 (Angles.value id)) := by
  filter_upwards [Angles.torus] with z a
  simpa only [Tracks.graph,turn,Angles.phase,Rotation.step,id_eq] using a id continuous_id

end SliceOscillations.Paths.Separation
