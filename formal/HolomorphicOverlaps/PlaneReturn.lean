import HolomorphicOverlaps.PlaneCover

/-!
# Reading the inverse of a comparison list on a prescribed compact set

Only a uniform forward approximation is assumed. Coverage is obtained
by composing with the exact inverse model and testing it on a small
ball about each target point. The comparison list is then read in
reverse, with each elementary ratio inverted.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {Ω D L A B J V : Set ℂ} {φ : ι → ℂ → ℂ}
  {δ r τ : ℝ} {m : ℕ} {w : List (Packet ι)} {q b : ℂ}

lemma pole_into (ha : IsCompact A) (hb : b ∉ A) (ho : IsOpen V) (hq : q ∈ V) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, MapsTo (poleMap q b τ) A V := by
  have hv : ContinuousOn (fun z => q + reciprocalAt b z) A :=
    continuousOn_const.add (pole_continuous hb)
  filter_upwards [zoom_small ho hq (ha.image_of_continuousOn hv)] with τ hs z hz
  have hm := hs (mem_image_of_mem _ (mem_image_of_mem _ hz))
  simpa only [zoom, add_sub_cancel_left, poleMap] using hm

namespace Packet

def Sends (D : Set ℂ) (w : List (Packet ι)) (J V : Set ℂ) : Prop :=
  J ⊆ domain D w ∧ MapsTo (eval w) J V

lemma valid.return_on (h : valid Ω φ L δ m w) (ctx : Stage Ω φ D L)
    (hq : q ∉ B) (ht : 0 < τ) (hr : 0 < r) (hk : ∀ x ∈ J, closedBall x r ⊆ B)
    (hs : poleMap b q τ '' B ⊆ domain D w)
    (he : ∀ z ∈ poleMap b q τ '' B, dist (eval w z) (poleMap q b τ z) < r / 2)
    (hv : MapsTo (poleMap b q τ) B V) : Sends D (turn w) J V := by
  let g := eval w ∘ poleMap b q τ
  have hg : ContinuousOn g B :=
    (h.analytic ctx).continuousOn.comp (poleMap_continuous _ _ hq) (image_subset_iff.mp hs)
  have hb (z : ℂ) (hz : z ∈ B) : dist (g z) z < r / 2 := by
    have hm := he _ (mem_image_of_mem _ hz)
    rw [poleMap_inverse _ ht (sub_ne_zero.mp (pole_ne hq z hz))] at hm
    exact hm
  have hu (x : ℂ) (hx : x ∈ J) : x ∈ domain D (turn w) ∧ eval (turn w) x ∈ V := by
    have hi : ball x r ⊆ B := ball_subset_closedBall.trans (hk x hx)
    have hop : IsOpen (g '' ball x r) := by
      rw [show g = eval w ∘ poleMap b q τ from rfl, Set.image_comp]
      exact h.open_image ctx (poleMap_open b ht (fun hz => hq (hi hz)) isOpen_ball)
        ((image_mono hi).trans hs)
    obtain ⟨z, hz, heq⟩ := near_identity_cover hr hop (hg.mono (hk x hx))
      (fun z hz => hb z (hk x hx hz))
    have h₁ := hs (mem_image_of_mem _ (hi hz))
    obtain ⟨h₂, h₃, _⟩ := h.itinerary ctx h₁
    change eval w (poleMap b q τ z) = x at heq
    rw [← heq, h₃]
    exact ⟨h₂, hv (hi hz)⟩
  exact ⟨fun _ hx => (hu _ hx).1, fun _ hx => (hu _ hx).2⟩

end Packet
end HolomorphicOverlaps
