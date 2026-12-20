import SliceOscillations.Paths.Tracks

/-! A residual set of angles has zero projection length throughout the forward
orbit. The angular graph returns arbitrarily late and arbitrarily close to any
zero record. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Dark

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution Orbit

def flat (x : Torus) : Prop := ∀ j, Angles.phase (turn j x) = 0

theorem residual_flat : ∀ᶠ x in residual Torus, flat x := by
  unfold flat
  refine eventually_countable_forall.mpr fun j => ?_
  let g := (Homeomorph.addRight (j • Rotation.shift)).trans e
  have h := (tendsto_residual_of_isOpenMap g.continuous g.isOpenMap).eventually
    (residual_of_dense_Gδ GPSharpness.residual.2 GPSharpness.residual.1)
  filter_upwards [h] with x m
  have t : volume (N (e (turn j x))) = 0 := GPSharpness.zero m
  rw [Angles.phase,Angles.len,measureReal_def,t,ENNReal.toReal_zero]

def small (d : ℕ) (ε : ℝ) : Set Torus :=
  ⋂ i : Fin d, {x | Angles.phase (turn i.val x) < ε}

theorem opened (d : ℕ) (ε : ℝ) : IsOpen (small d ε) := by
  refine isOpen_iInter_of_finite fun i => isOpen_iff_mem_nhds.mpr fun x m => ?_
  exact ((continuous_turn i.val).tendsto x).eventually (Extrema.UpperEnvelope.near _ m)

theorem late (x u : Torus) {ε : ℝ} (p : 0 < ε) (d L : ℕ) :
    ∃ n ≥ L, dist (turn n x) u < ε ∧ ∀ i < d, Angles.phase (turn (n+i) x) < ε := by
  obtain ⟨w,a,b⟩ := (dense_of_mem_residual residual_flat).exists_mem_open isOpen_ball
    ⟨u,mem_ball_self p⟩
  have m : w ∈ small d ε :=
    mem_iInter.mpr fun i => (a i.val).trans_lt p
  obtain ⟨k,h,t⟩ := Syndetic.reaches (turn L x)
    (isOpen_ball.inter (opened d ε)) ⟨w,b,m⟩
  refine ⟨L+k,Nat.le_add_right _ _,?_,fun i l => ?_⟩
  · rw [← turn_add]
    exact h
  rw [← turn_add,← turn_add]
  exact mem_iInter.mp t ⟨i,l⟩

theorem collapse (x u : Torus) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      Tendsto (fun j => turn (s j) x) atTop (𝓝 u) ∧
      ∀ i : ℕ, Tendsto (fun j => Angles.phase (turn (s j+i) x)) atTop (𝓝 0) := by
  choose s b r g using fun n => late x u
    (show 0 < Truncation.radius n by unfold Truncation.radius; positivity) n n
  refine ⟨s,tendsto_atTop_mono b tendsto_id,Metric.tendsto_nhds.mpr ?_,fun i =>
    Metric.tendsto_nhds.mpr ?_⟩
  · intro ε p
    filter_upwards [Truncation.limit.eventually (gt_mem_nhds p)] with j l
    exact (r j).trans l
  intro ε p
  filter_upwards [Truncation.limit.eventually (gt_mem_nhds p),eventually_gt_atTop i] with j l a
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Statistics.nonneg _)]
  exact (g j i a).trans l

end SliceOscillations.Paths.Dark
