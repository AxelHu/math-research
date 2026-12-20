import HolomorphicOverlaps.PlaneRates

/-!
# Shrinking the entire chosen word in the linearizing coordinate

This gives the denominator chart and the common normalization, as well
as the range control needed to evaluate the normalized gap.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {Ω K : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι}
  {μ u : ℂ} {r M σ d R U L a θ : ℝ} {v : Bool → List ι} {m : ℕ}

lemma Selection.input_disk (s : Selection Ω K φ v r σ d)
    (hu : ScaleRoom r σ d (2 * M / r) R U) (hl : 0 < L)
    (ht : Ready σ d U r 0 L a θ m) (he : ‖u‖ = L ^ m) :
    closedBall (0 : ℂ) (2 * R * ‖u‖) ⊆ closedBall 0 (32 * r) := by
  rw [he]
  exact closedBall_subset_closedBall ((hu.room hl ht).trans (by linarith [s.radius]))

lemma Selection.input (s : Selection Ω K φ v r σ d)
    (hu : ScaleRoom r σ d (2 * M / r) R U) (hl : 0 < L)
    (ht : Ready σ d U r 0 L a θ m) (he : ‖u‖ = L ^ m)
    {z : ℂ} (hz : z ∈ closedBall 0 (2 * R)) : u * z ∈ Ω := by
  apply s.sub
  apply s.input_disk hu hl ht he
  rw [mem_closedBall_zero_iff, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) (norm_nonneg _)

lemma Selection.shrunk_image (s : Selection Ω K φ v r σ d) (h : Chart Ω φ f μ)
    (hb : Ω ⊆ closedBall 0 M) (hu : ScaleRoom r σ d (2 * M / r) R U)
    (hl : 0 < L) (ht : Ready σ d U r 0 L a θ m) (he : ‖u‖ = L ^ m)
    (p : List ι) {z : ℂ} (hz : z ∈ closedBall 0 (2 * R)) :
    word φ p (u * z) ∈ closedBall (word φ p 0) (4 * U * L^m) := by
  have hm : ‖u * z‖ ≤ 2 * R * ‖u‖ := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) (norm_nonneg _)
  have hv := s.image h hb p (s.input_disk hu hl ht he (mem_closedBall_zero_iff.mpr hm))
  apply mem_closedBall.mpr
  refine hv.trans ((mul_le_mul_of_nonneg_left hm hu.cauchy.le).trans ?_)
  rw [he, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [hu.image, hu.positive]) (by positivity)

theorem Selection.outer_zoom (s : Selection Ω K φ v r σ d) (h : Chart Ω φ f μ)
    (hk : Anchor Ω K φ) (hb : Ω ⊆ closedBall 0 M) (hu : ScaleRoom r σ d (2 * M / r) R U)
    (hl : 0 < L) (ht : Ready σ d U r 0 L a θ m) (he : ‖u‖ = L ^ m)
    (w : Fin m → Bool) (p : List ι) (hn : p.length ≤ 2 ^ m) :
    Zoom (shrink (word φ (binaryList v m w ++ p)) u) R θ
      (deriv (word φ (binaryList v m w ++ p)) 0 * u) := by
  let W := binaryList v m w ++ p
  have hσ := s.separated.positive
  have hσ' := s.separated.small
  have hd := s.separated.distinct
  have ha := (h.regular W).analytic
  have hnc := (h.regular W).noncritical
  have hv := slope_control s.radius hσ hu.cauchy hn (ha.deriv.mono s.sub)
    (fun _ hz => hnc _ (s.sub hz)) (fun _ hz => s.derivative h hb W hz)
    (s.combined hk h w p)
  have hsub : closedBall (0 : ℂ) (2 * R * ‖u‖) ⊆ closedBall 0 (2 * r) :=
    closedBall_subset_closedBall (by rw [he]; linarith [hu.room hl ht, s.radius])
  have hpos := hu.input
  have hne : u ≠ 0 := norm_pos_iff.mp (he.symm ▸ pow_pos hl m)
  apply zoom_shrink hu.input ht.nonneg ht.small hne
    (ha.mono ((s.input_disk hu hl ht he).trans s.sub)) (hnc _ h.zero)
    (D := slopeCost σ (2 * M / r) r * 2 ^ m)
  · exact ⟨by positivity, hv.bound, hv.analytic.mono hsub, fun _ hz => hv.estimate _ (hsub hz)⟩
  rw [he]
  exact hu.variation s.radius hσ hσ' hd hl ht

end HolomorphicOverlaps
