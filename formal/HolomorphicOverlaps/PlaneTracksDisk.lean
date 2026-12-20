import HolomorphicOverlaps.PlaneTracks

/-!
# The tracks of the witnessed comparison graph
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric

namespace Arena

variable {S I κ ι : Type*} {b : κ → κ} {F : κ → PartialEquiv I I}
  {A : Layout κ} {Ω D L : Set ℂ} {e δ η τ c : ℝ} {m : ℕ}
  {φ : ι → ℂ → ℂ} {W : κ → List (Packet ι)} {R : I → ℂ → ℂ}
  (g : Arena S I κ b F)

def move (W : κ → List (Packet ι)) (i : S) := Packet.eval (W (g.label i))

def shift (R : I → ℂ → ℂ) (i : S) (z : ℂ) := R (g.base i) z - z

theorem tracks (h : Packet.DiskAction Ω φ D L δ m A b e c W)
    (hi : Packet.Intertwines A b W F R e τ)
    (hs : ∀ s, A.disk s 0 ⊆ D) (hr : CloseOn D R η)
    (he : 0 < e) (hη : η ≤ e) (hτ : 0 < τ) :
    g.Tracks A (g.move W) (g.shift R) e η τ c := by
  have hh {i j : S} (hij : g.join i j) : g.zone A i ⊆ A.allowed (b (g.label j)) e :=
    (A.disk_mono _ he.le).trans (A.into_allowed (g.step hij).1 e)
  have hb (i : S) (z : ℂ) (hz : z ∈ g.zone A i) : ‖g.shift R i z‖ ≤ η :=
    hr _ z (hs _ hz)
  have hu {i j : S} (hij : g.join i j) (z : ℂ) (hz : z ∈ g.zone A i) :
      ‖R (g.base j) (g.move W j z) - g.move W j (R (g.base i) z)‖ ≤ τ := by
    obtain ⟨hn, hsrc, hdst⟩ := g.step hij
    have hb := hi.edge _ _ hsrc z (A.into_allowed hn _ (A.disk_mono _ (half_pos he).le hz))
    rw [hdst] at hb
    exact hb
  refine ⟨he, h.lower_pos, h.lower_lt, hτ, hb, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij z hz
    have hm := (h.disks (g.label j)).image (hh hij hz)
    simpa only [zone, Layout.disk, add_zero, move] using ball_subset_closedBall hm
  · intro i j hij x hx y hy
    exact h.contraction _ _ (g.step hij).1 x (A.disk_mono _ he.le hx) y (A.disk_mono _ he.le hy)
  · intro i k j hij hkj x hx y hy
    exact h.lower _ x (hh hij hx) y (hh hkj hy)
  · intro i j hij z hz
    have hv := h.contraction _ _ (g.step hij).1 _ (A.thick _ hz ((hb i z hz).trans hη))
      z (A.disk_mono _ he.le hz)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hu hij z hz) hv)
  · intro i j hij z hz
    have hv := h.lower (g.label j) _ (A.into_allowed (g.step hij).1 _
      (A.thick _ hz ((hb i z hz).trans hη))) z (hh hij hz)
    have hw := hu hij z hz
    rw [norm_sub_rev] at hw
    exact hv.trans ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hw le_rfl))

end Arena
end HolomorphicOverlaps
