import SliceOscillations.Scalars.Bounds

/-! The angular coordinate of a limiting cloud is deterministic.
Its residual measure lives on the projected set of that direction. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Phase

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Transfer.Affine Transfer.Graph Atoms Bounds

variable {z : Space} {x : Torus} {μ : FiniteMeasure Space} {s : ℕ → ℕ}

theorem angle (u : Tendsto (fun j => cloud z (s j)) Weak.along (𝓝 μ))
    (a : Tendsto (fun j => turn z.1 (s j)) Weak.along (𝓝 x)) :
    ∀ᵐ b ∂(μ : Measure Space), b.1 = x := by
  have each (n : ℕ) : ∀ᵐ b ∂(μ : Measure Space), dist b.1 x ≤ 1/((n:ℝ)+1) := by
    let r : ℝ := 1/((n:ℝ)+1)
    have o : IsOpen {b : Space | r < dist b.1 x} :=
      isOpen_lt continuous_const (continuous_fst.dist continuous_const)
    rw [ae_iff]
    simp only [not_le]
    apply le_antisymm _ bot_le
    apply Weak.open_bound u o (tendsto_const_nhds (x := (0:ℝ≥0∞)))
    filter_upwards [a.eventually (ball_mem_nhds x (show 0 < r by unfold r; positivity))] with j h
    exact le_of_eq (vanishes z _ _ (fun _ _ => not_lt.mpr (mem_ball.mp h).le))
  filter_upwards [ae_all_iff.mpr each] with b h
  by_contra ne
  obtain ⟨n,l⟩ := exists_nat_one_div_lt (dist_pos.mpr ne)
  exact (h n).not_gt l

theorem supported (h : μ graphᶜ = 0) (b : ∀ᵐ w ∂(μ : Measure Space), w.1 = x) :
    ∀ᵐ y ∂output μ, y ∈ N (e x) := by
  have a : ∀ᵐ w ∂(μ : Measure Space), w ∈ Transfer.Graph.graph :=
    ae_iff.mpr ((FiniteMeasure.null_iff_toMeasure_null μ _).mp h)
  have c : IsCompact (N (e x)) := tiny.compact.image (continuous_project _)
  refine (ae_map_iff measurable_snd.aemeasurable c.measurableSet).mpr ?_
  filter_upwards [a,b] with w m i
  rw [← i]
  exact m

theorem reduce {k : ℕ} (w : Word k) (b : ∀ᵐ a ∂(μ : Measure Space), a.1 = x) :
    (μ : Measure Space).map (Prod.snd ∘ takeWord w) =
      (output μ).map (Branches.inverse (e x) w) := by
  rw [output,Measure.map_map (continuous_inverse _ _).measurable measurable_snd]
  apply Measure.map_congr
  filter_upwards [b] with a t
  change Branches.inverse (e a.1) w a.2 = Branches.inverse (e x) w a.2
  rw [t]

theorem size (u : Tendsto (fun j => cloud z (s j)) Weak.along (𝓝 μ))
    {b : ℝ} (t : Tendsto (fun j => Distribution.CountLaw.sample (e z.1) z.2 (s j))
      Weak.along (𝓝 b)) : (output μ).real univ = b := by
  have p := NNReal.continuous_coe.continuousAt.tendsto.comp u.mass
  simp only [comp_def,Atoms.mass] at p
  rw [output,Measure.real,Measure.map_apply measurable_snd MeasurableSet.univ,
    preimage_univ,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  exact tendsto_nhds_unique p t

end SliceOscillations.Scalars.Phase
