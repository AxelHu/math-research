import SliceOscillations.Scalars.Proportions

/-! The set of admissible scales is compact. Both endpoint graphs lie
on the same typical hull and give different invariant laws. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Scales

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Proportions

def plot (z : ℝ × Torus) := draw z.1 z.2

def allowed (X : Set Space) :=
  {c : ℝ | c ∈ Icc (0:ℝ) 1 ∧ ∀ᵐ x ∂Stationary.base, draw c x ∈ X}

theorem measurable_plot : Measurable plot :=
  measurable_snd.prodMk (measurable_pi_lambda _ fun i => measurable_fst.mul
    (Distribution.Angles.phase_meas.comp ((continuous_turn i).measurable.comp measurable_snd)))

theorem measurable_draw (c : ℝ) : Measurable (draw c) :=
  measurable_plot.comp measurable_prodMk_left

theorem continuous_draw (x : Torus) : Continuous (fun c => draw c x) :=
  continuous_const.prodMk (continuous_pi fun _ => continuous_id.mul continuous_const)

theorem closed {X : Set Space} (h : IsClosed X) : IsClosed (allowed X) := by
  refine isClosed_of_closure_subset fun a ha => ?_
  obtain ⟨c,p,t⟩ := mem_closure_iff_seq_limit.mp ha
  refine ⟨isClosed_Icc.mem_of_tendsto t (Eventually.of_forall fun n => (p n).1),?_⟩
  filter_upwards [ae_all_iff.mpr fun i => (p i).2] with x hx
  exact h.mem_of_tendsto (((continuous_draw x).tendsto _).comp t) (Eventually.of_forall hx)

theorem compact {X : Set Space} (h : IsClosed X) : IsCompact (allowed X) :=
  isCompact_Icc.of_isClosed_subset (closed h) (fun _ m => m.1)

theorem endpoints {x : Torus} {y : ℝ} (h : Main.Good x y) :
    0 ∈ allowed (Order.actual x y) ∧ 1 ∈ allowed (Order.actual x y) := by
  have zero (a : Torus) : draw 0 a = Tracks.zero a := by
    simp [draw,Tracks.zero]
    rfl
  have one (a : Torus) : draw 1 a = Tracks.graph a := by simp [draw,Tracks.graph]
  refine ⟨⟨by simp,ae_of_all _ fun a => ?_⟩,⟨by simp,?_⟩⟩
  · rw [zero]
    exact Minimal.zero_inside h.1 h.2 (mem_range_self a)
  filter_upwards [Stationary.lift_ae (Main.angular h)] with a p
  rw [one]
  exact p.1

theorem all_angles {X : Set Space} (h : IsClosed X) :
    ∀ᵐ x ∂Stationary.base, ∀ c ∈ allowed X, draw c x ∈ X := by
  obtain ⟨S,sub,count,dense⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (allowed X)).exists_countable_dense_subset
  have many : ∀ᵐ x ∂Stationary.base, ∀ c ∈ S, draw c x ∈ X :=
    (ae_ball_iff count).mpr fun c hc => (sub hc).2
  filter_upwards [many] with x hS c hc
  have a : S ⊆ (fun t => draw t x) ⁻¹' X := fun t ht => hS t ht
  exact closure_minimal a (h.preimage (continuous_draw x)) (dense hc)

end SliceOscillations.Scalars.Scales
