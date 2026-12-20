import HolomorphicOverlaps.PlaneBasin

/-!
# Equicontinuity of the positive iterates

The domain need not be bounded. The same ball at the source works for
every positive iterate, since its image lies in the bounded first image.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {Ω : Set ℂ} {x y o μ : ℂ} {F : ℂ → ℂ} {r ρ : ℝ}

theorem Regular.close_iterates (h : Regular Ω F) (hd : IsOpen Ω)
    (hb : Bornology.IsBounded (F '' Ω)) (hx : x ∈ Ω) (hr : 0 < r) :
    ∀ᶠ y in 𝓝 x, ∀ n : ℕ, dist (F^[n + 1] y) (F^[n + 1] x) < r := by
  obtain ⟨a, ha, hsub⟩ := Metric.mem_nhds_iff.mp (hd.mem_nhds hx)
  obtain ⟨M, _, hM⟩ := hb.subset_closedBall_lt 0 (0 : ℂ)
  have he : Continuous (fun y : ℂ => (2 * M / a) * dist y x) :=
    continuous_const.mul (continuous_id.dist continuous_const)
  have hl : (2 * M / a) * dist x x < r := by simpa
  filter_upwards [ball_mem_nhds x ha, he.continuousAt.eventually (gt_mem_nhds hl)] with y hy hc
  intro n
  have hh (z : ℂ) (hz : z ∈ Ω) : dist (F^[n + 1] z) 0 ≤ M := by
    rw [iterate_succ_apply']
    exact mem_closedBall.mp (hM (mem_image_of_mem F (h.maps.iterate n hz)))
  refine lt_of_le_of_lt (Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (((h.iterates _).analytic.mono hsub).differentiableOn) ?_ hy) hc
  intro z hz
  rw [mem_closedBall]
  linarith [hh x hx, hh z (hsub hz), dist_triangle (F^[n + 1] z) 0 (F^[n + 1] x),
    dist_comm 0 (F^[n + 1] x)]

def Enters (F : ℂ → ℂ) (o : ℂ) (r : ℝ) (x : ℂ) : Prop :=
  ∃ n : ℕ, F^[n] x ∈ ball o r

lemma Enters.neighbor (h : Enters F o r x) (hr : 0 < r)
    (ha : Attractor (ball o r) F o μ ρ)
    (hc : ∀ n : ℕ, dist (F^[n + 1] y) (F^[n + 1] x) < r / 2) :
    Enters F o r y := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨n, hn⟩ := ((ha.approaches (ha.maps hj)).eventually
    (ball_mem_nhds o (half_pos hr))).exists
  change F^[n] (F (F^[j] x)) ∈ ball o (r / 2) at hn
  rw [← iterate_succ_apply' F j x, ← iterate_add_apply F n (j + 1) x, ← Nat.add_assoc] at hn
  exact ⟨n + j + 1, mem_ball.mpr (by
    linarith [mem_ball.mp hn, hc (n + j), dist_triangle (F^[n + j + 1] y)
      (F^[n + j + 1] x) o])⟩

end HolomorphicOverlaps
