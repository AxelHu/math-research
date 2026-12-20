import SliceOscillations.Weyl.Empirical

/-! Long intervals lose their ends. We keep the starts arbitrary and use
the same ultrafilter as in the residual argument. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Invariance

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Windows Empirical Scalars.Weak Extrema.BlockMath

variable {p : Space} {s n : ℕ → ℕ} {μ : FiniteMeasure Space}

def Converges (p : Space) (s n : ℕ → ℕ) (μ : FiniteMeasure Space) :=
  Tendsto (fun j => sample p (s j) (n j)) along (𝓝 μ)

theorem extract (h : IsCompact (orbit p)) (s n : ℕ → ℕ) :
    ∃ μ : FiniteMeasure Space, μ (orbit p)ᶜ = 0 ∧ Converges p s n μ :=
  Scalars.Weak.limit h 1 _ fun _ => ⟨Empirical.upper _ _ _,Empirical.support _ _ _⟩

theorem probability (t : Tendsto n atTop atTop) (h : Converges p s n μ) :
    IsProbabilityMeasure (μ : Measure Space) := by
  refine ⟨tendsto_nhds_unique (Scalars.Weak.total h) (tendsto_const_nhds.congr' ?_)⟩
  exact ((t.mono_left late).eventually (eventually_gt_atTop 0)).mono
    fun j a => (Empirical.total p (s j) a).symm

theorem integral (h : Converges p s n μ) (F : BoundedContinuousFunction Space ℝ) :
    Tendsto (fun j => mean p F (s j) (n j)) along (𝓝 (∫ q, F q ∂(μ : Measure Space))) := by
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h F).congr'
    (Eventually.of_forall fun j => Empirical.read p F (s j) (n j))

theorem fixed (t : Tendsto n atTop atTop) (h : Converges p s n μ) :
    Fixed (μ : Measure Space) := by
  refine ⟨(continuous_move 1).measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (continuous_move 1).measurable.aemeasurable
    F.continuous.measurable.aestronglyMeasurable]
  let G := F.compContinuous ⟨move 1,continuous_move 1⟩
  have b (i : ℕ) : |sequence p F i| ≤ ‖F‖ := by
    rw [← Real.norm_eq_abs]
    exact F.norm_coe_le_norm _
  apply Eq.symm
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ((integral h F).sub (integral h G)) ?_
  refine Metric.tendsto_nhds.mpr fun ε a => ?_
  filter_upwards [(t.mono_left late).eventually (small ‖F‖ 1 a)] with j hj
  rw [Real.dist_eq,sub_zero]
  change |mean p F (s j) (n j) - mean p (fun q => F (move 1 q)) (s j) (n j)| < ε
  rw [Windows.next]
  exact (slide b (s j) 1 (n j)).trans_lt hj

end SliceOscillations.Weyl.Invariance
