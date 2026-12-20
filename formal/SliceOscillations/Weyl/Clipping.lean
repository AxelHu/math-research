import SliceOscillations.Weyl.Support

/-! A continuous observable may grow arbitrarily away from the observed
orbit. Clipping it there preserves every window and every stationary integral. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Clipping

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Windows

variable {p : Space} {F : Space → ℝ} {μ : Measure Space}

theorem extend (k : IsCompact (orbit p)) (h : Continuous F) :
    ∃ G : BoundedContinuousFunction Space ℝ, EqOn G F (orbit p) := by
  obtain ⟨C,b⟩ := k.exists_bound_of_continuousOn h.continuousOn
  have a : 0 ≤ C := (norm_nonneg _).trans (b _ (visit p 0))
  let g := fun q => max (-C) (min C (F q))
  have c : Continuous g := continuous_const.max (continuous_const.min h)
  have d (q : Space) : ‖g q‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup g c C d,fun q r => ?_⟩
  have m := b q r
  rw [Real.norm_eq_abs,abs_le] at m
  change max (-C) (min C (F q)) = F q
  rw [min_eq_right m.2,max_eq_right m.1]

theorem sequence_eq {G : Space → ℝ} (e : EqOn G F (orbit p)) :
    sequence p G = sequence p F := funext fun i => e (visit p i)

theorem ae_eq (h : On (hull p.1 p.2) μ) {G : Space → ℝ} (e : EqOn G F (orbit p)) :
    G =ᵐ[μ] F :=
  h.2.mono fun _ a => e (inside a)

theorem extract (k : IsCompact (orbit p)) (s n : ℕ → ℕ) (t : Tendsto n atTop atTop) :
    ∃ μ : Measure Space, IsProbabilityMeasure μ ∧ On (hull p.1 p.2) μ ∧
      ∀ F : Space → ℝ, Continuous F →
        Tendsto (fun j => mean p F (s j) (n j)) Scalars.Weak.along (𝓝 (∫ q, F q ∂μ)) := by
  obtain ⟨ν,i,m,u⟩ := Support.select k s n t
  refine ⟨ν,i,m,fun F h => ?_⟩
  obtain ⟨G,e⟩ := extend k h
  have a := Invariance.integral u G
  unfold Windows.mean at a ⊢
  rw [sequence_eq e,integral_congr_ae (ae_eq m e)] at a
  exact a

end SliceOscillations.Weyl.Clipping
