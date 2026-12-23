import CutOverlaps.PacketGainGuardArrows

/-! A single marked block incurs positive conditional relative
entropy in at least one time direction, uniformly over all
external past and future spaces. -/

noncomputable section
open AnalyticOverlaps.Guard Finset
open scoped Classical
namespace DistinctPressure.PacketGain.Guarding

open HolomorphicOverlaps HolomorphicOverlaps.Packet AnalyticOverlaps.Field

variable {ι κ : Type*} {U : Type} {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
  {A : Layout κ} {b : κ → κ} {W : κ → List (Packet ι)}
  {δ e a α : ℝ} {m M : ℕ} {c : Coding ι U m} {u : Bool → κ}
  [Fintype U] [Nonempty U] [DecidableEq U]

theorem charge_of_rate (v : Calibration Ω Δ L φ H c A b W δ e a α)
    (g : Rate v u K M) : ∃ cost > 0, Charge Ω K (c.map φ) v.σ M cost := by
  let D := 6*(Fintype.card U:ℝ)
  have hp : 0 < D := by unfold D; positivity
  let r := min (1/2) (v.d/D)
  have hr : 0 < r := lt_min (by norm_num) (div_pos v.bounds.threshold.positive hp)
  have cap : r ≤ 1/2 := min_le_left _ _
  have budget : D*r ≤ v.d := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp (min_le_right _ _)
  refine ⟨r^2,by positivity,?_⟩
  intro I fi di ne E z sym p q P Q k hz h hk inp out step moves
  by_contra! small
  let a₀ := Classical.arbitrary U
  obtain ⟨pairs⟩ := pairs E sym p q a₀
  have known := pairs.realized (by positivity) inp out step
  have no := g.incompatible known (fun i hi => moves _ (pairs.witness hi).1) hk
  apply no _ pairs.supported (layer (token E a₀) z) (layer_nonneg _ hz) (token_total a₀ p h)
  intro s
  have fit (j : U) := (pairs.balance hz h hr cap small.le j).trans budget
  refine (travel_loss (layer_nonneg (token E a₀) hz) (layer_nonneg (token E a₀) hz)
    rfl fit (reports c (W (u s)))).trans ?_
  simpa only [reports, List.length_map] using v.bounds.threshold.length (u s)


end DistinctPressure.PacketGain.Guarding
