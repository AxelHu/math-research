import HolomorphicOverlaps.PlaneLayout
import AnalyticOverlaps.FieldMetric

/-!
# A pair of inverse lists on all the allowed enlarged disks
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι κ : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ} {p : ℂ}
  {A : Layout κ} {s t : κ} {δ e η R : ℝ} {m : ℕ} {w : List (Packet ι)}

namespace Packet

structure Attracts (D : Set ℂ) (w : List (Packet ι)) (A : Layout κ)
    (s t : κ) (e : ℝ) : Prop where
  inside : A.allowed t e ⊆ domain D w
  image : MapsTo (eval w) (A.allowed t e) (ball (A.center s) (A.radius s))
  upper : ∀ z ∈ A.allowed t e, ‖deriv (eval w) z‖ ≤ 1 / 4

lemma valid.attract (h : valid Ω φ L δ m w) (ctx : Stage Ω φ D L)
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
    ((h.analytic ctx).mono (hk.trans ht.1)).differentiableOn _ (mem_ball_self he)
  intro u hu
  rw [mem_closedBall]
  linarith [dist_triangle (eval w u) (A.center s) (eval w z),
    dist_comm (A.center s) (eval w z), mem_ball.mp (ht.2 (hk hu)),
    mem_ball.mp (ht.2 (hm hz))]

lemma Attracts.lipschitz (h : Attracts D w A s t e) (hw : valid Ω φ L δ m w)
    (ctx : Stage Ω φ D L) {j : κ} (hj : j ≠ t) :
    ∀ z ∈ A.disk j e, ∀ u ∈ A.disk j e, ‖eval w z - eval w u‖ ≤ (1 / 4) * ‖z - u‖ := by
  intro z hz u hu
  have hi := A.into_allowed hj e
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hw.analytic ctx x (h.inside (hi hx))).differentiableAt)
      (fun x hx => h.upper x (hi hx)) hu hz

end Packet

variable [Finite κ]

theorem Stage.pair (ctx : Stage Ω φ D L) (i : ι) (hd : closedBall p R ⊆ D)
    (he : 0 < e) (ha : A.Room p R (e + e + e)) (s t : κ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ w : List (Packet ι), Packet.valid Ω φ L δ m w ∧
      Packet.Attracts D w A s t e ∧ Packet.Attracts D (Packet.turn w) A t s e := by
  let η := min (e / 8) (min (A.radius s) (A.radius t))
  have hη : 0 < η := lt_min (by positivity) (lt_min (ha.pos s) (ha.pos t))
  have hm : 8 * η ≤ e := by
    have hle : η ≤ e / 8 := min_le_left _ _
    linarith
  have hst : η ≤ A.radius s ∧ η ≤ A.radius t := le_min_iff.mp (min_le_right _ _)
  have hpos : 0 ≤ e + e + e := by positivity
  obtain ⟨τ, ht, hu, hv, hh⟩ := ctx.choose_model hd (ha.packing hpos t) (ha.packing hpos s)
    rfl rfl (ha.bounds t) (ha.bounds s) (ha.exclude hpos s) (ha.exclude hpos t)
    (ha.center_mem hpos s) (ha.center_mem hpos t) (half_pos hη)
  have hk (x : ℂ) (hx : x ∈ A.allowed s (e + e)) :=
    A.allowed_thicken s hx e
  filter_upwards [ctx.read_model i ht hh hu hv (ha.exclude hpos s) he hk hη hδ] with m h
  obtain ⟨w, hw, h₁, h₂⟩ := h
  have hsub := A.allowed_mono t (le_add_of_nonneg_right he.le : e + e ≤ e + e + e)
  exact ⟨w, hw, hw.attract ctx he hst.1 hm ⟨hsub.trans h₁.1, h₁.2.mono_left hsub⟩,
    hw.turned.attract ctx he hst.2 hm h₂⟩

end HolomorphicOverlaps
