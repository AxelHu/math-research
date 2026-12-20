import SliceOscillations.Weyl.Attain

/-! An upper and lower bound on stationary means, both attained, determine
the full interval of long-window means even for arbitrarily late starts. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Exact

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Extrema

def Range (p : Space) (F : Space → ℝ) (u v : ℝ) : Prop :=
  u ≤ v ∧ ∀ ε > 0, ∀ᶠ n in atTop,
    (∀ s, Windows.mean p F s n ∈ Ioo (u-ε) (v+ε)) ∧
    ∀ L : ℕ, ∀ z ∈ Icc u v, ∃ s ≥ L, |Windows.mean p F s n - z| < ε

variable {p : Space} {F : Space → ℝ} {u v : ℝ}

theorem all (k : IsCompact (Windows.orbit p)) (h : Continuous F)
    (r : ∀ μ : Measure Space, IsProbabilityMeasure μ → On (hull p.1 p.2) μ →
      (∫ q, F q ∂μ) ∈ Icc u v)
    {α β : Measure Space} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (a : On (hull p.1 p.2) α) (b : On (hull p.1 p.2) β)
    (e : (∫ q, F q ∂α) = u) (f : (∫ q, F q ∂β) = v) :
    Range p F u v := by
  have uv := (r α inferInstance a).2
  rw [e] at uv
  refine ⟨uv,fun ε t => ?_⟩
  have bound : ∀ᶠ n in atTop, ∀ s, Windows.mean p F s n ∈ Ioo (u-ε) (v+ε) := by
    apply Uniform.eventually_inside k h isOpen_Ioo
    intro μ i m
    obtain ⟨h₁,h₂⟩ := r μ i m
    exact ⟨by linarith,by linarith⟩
  obtain ⟨B,c⟩ := Uniform.bound k h
  filter_upwards [bound,BlockMath.small B 1 t,eventually_gt_atTop 0] with n d tiny g
  refine ⟨d,fun L z hz => ?_⟩
  obtain ⟨s,u₁,i⟩ := Attain.above k b h (by linarith [hz.2] : z-ε < ∫ q, F q ∂β) g L
  obtain ⟨r',v₁,j⟩ := Attain.below k a h (by linarith [hz.1] : (∫ q, F q ∂α) < z+ε) g s
  obtain ⟨w,l,q⟩ := Crossing.step (f := fun i => Windows.mean p F i n) (z := z) (ε := ε)
    (fun y => (BlockMath.slide c y 1 n).trans_lt tiny) i ⟨r',v₁,j⟩
  exact ⟨w,u₁.trans l,q⟩

end SliceOscillations.Weyl.Exact
