import CutOverlaps.HistoryReverse

/-! Cauchy bounds for the upper-disk action, as in PlaneAttract. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open HolomorphicOverlaps.Packet
namespace Surface

variable {ι : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ} {δ : ℝ} {m : ℕ}
    {w : List (Packet ι)} {x : ℂ} (ctx : Surface Ω φ D L)
include ctx

variable {κ : Type*} {A : Layout κ} {s t : κ} {e η : ℝ}

lemma attract (h : valid Ω φ L δ m w)
    (he : 0 < e) (hs : η ≤ A.radius s) (hn : 8 * η ≤ e)
    (ht : Sends D w (A.allowed t (e + e)) (ball (A.center s) η)) :
    Attracts D w A s t e := by
  have hm := A.allowed_mono t (le_add_of_nonneg_right he.le : e ≤ e + e)
  refine ⟨hm.trans ht.1, ht.2.mono hm (ball_subset_ball hs), ?_⟩
  intro z hz
  have hk := ball_subset_closedBall.trans (A.allowed_thicken t hz e)
  rw [← dslope_same]
  refine le_trans (b := 2 * η / e) ?_ ((div_le_iff₀ he).mpr (by linarith))
  apply Complex.norm_dslope_le_div_of_mapsTo_ball
    ((ctx.analytic h).mono (hk.trans ht.1)).differentiableOn _ (mem_ball_self he)
  intro u hu
  rw [mem_closedBall]
  linarith [dist_triangle (eval w u) (A.center s) (eval w z),
    dist_comm (A.center s) (eval w z), mem_ball.mp (ht.2 (hk hu)),
    mem_ball.mp (ht.2 (hm hz))]

lemma lipschitz (h : Attracts D w A s t e) (hw : valid Ω φ L δ m w)
    {j : κ} (hj : j ≠ t) :
    ∀ z ∈ A.disk j e, ∀ u ∈ A.disk j e, ‖eval w z - eval w u‖ ≤ (1 / 4) * ‖z - u‖ := by
  intro z hz u hu
  have hi := A.into_allowed hj e
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (ctx.analytic hw x (h.inside (hi hx))).differentiableAt)
      (fun x hx => h.upper x (hi hx)) hu hz

end Surface
end CutOverlaps.History
