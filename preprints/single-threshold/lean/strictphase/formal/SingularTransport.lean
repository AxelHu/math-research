import PrefixCover
import MutualCover

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory

variable {S I X : Type*} [Fintype I] [TopologicalSpace X] [MeasurableSpace X]
    [T2Space X] [OpensMeasurableSpace X]

open Filter Topology

namespace Images

variable {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    {μ : S → Measure X} {ν : Measure X} [∀ s, IsProbabilityMeasure (μ s)]
    [IsFiniteMeasureOnCompacts ν] (T : Images P H μ ν)

include T

/-- With a uniformly tight family it is enough to start arbitrarily high.
    No bounded support, separation or injectivity assumption occurs. -/
theorem singular (w : Walk P H M D J) {b : ℕ} {v : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hv : 0 < v)
    (tight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ∀ s, (μ s).real Kᶜ ≤ ε)
    {ρ : Measure X} [IsProbabilityMeasure ρ]
    (start : ∀ L : ℝ, ∃ s, μ s = ρ ∧ L < H s) :
    ρ ⟂ₘ ν := by
  apply singular_of_covers
  intro ε he
  have hsmall : 0 < ε/3 := by positivity
  obtain ⟨K,hK,htail⟩ := tight _ hsmall
  have ht : Tendsto (fun x : ℝ => Real.exp (-x) * ν.real K) atTop (𝓝 0) := by
    simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (ν.real K)
  obtain ⟨L,hL⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hsmall))
  obtain ⟨s,hr,hs⟩ := start (max L 0)
  have h₁ : L ≤ H s := (le_max_left _ _).trans hs.le
  have h₂ : 0 < H s := (le_max_right _ _).trans_lt hs
  obtain ⟨n,hn⟩ := walk_survives_rarely w var hv s h₂ hsmall
  refine ⟨T.cover K n s, T.compact hK n s, ?_⟩
  have vol : ν.real (T.cover K n s) ≤ ε/3 :=
    (T.volume hK n s).trans (hL _ h₁).le
  have loss := T.loss hK hsmall.le htail n s
  rw [hr] at loss
  linarith

end Images
end FlagRecovery.Barrier
