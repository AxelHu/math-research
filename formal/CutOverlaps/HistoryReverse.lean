import CutOverlaps.HistorySafe

/-! Local versions of PlaneCover and PlaneReturn. A small perturbation
of the identity covers the shrunken test disk from the reverse side. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open HolomorphicOverlaps.Packet
namespace Surface

variable {ι : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ} {δ : ℝ} {m : ℕ}
    {w : List (Packet ι)} {x : ℂ} (ctx : Surface Ω φ D L)
include ctx

variable {A B J U V : Set ℂ} {q b : ℂ} {r τ : ℝ}

lemma open_image (h : Packet.valid Ω φ L δ m w)
    (ho : IsOpen U) (hu : U ⊆ Packet.domain D w) : IsOpen (Packet.eval w '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  rw [← (ctx.analytic h x (hu hx)).hasStrictDerivAt.map_nhds_eq
    (ctx.noncritical h (hu hx)), Filter.mem_map]
  exact mem_of_superset (ho.mem_nhds hx) (subset_preimage_image (Packet.eval w) U)

lemma return_on (h : valid Ω φ L δ m w)
    (hq : q ∉ B) (ht : 0 < τ) (hr : 0 < r) (hk : ∀ x ∈ J, closedBall x r ⊆ B)
    (hs : poleMap b q τ '' B ⊆ domain D w)
    (he : ∀ z ∈ poleMap b q τ '' B, dist (eval w z) (poleMap q b τ z) < r / 2)
    (hv : MapsTo (poleMap b q τ) B V) : Sends D (turn w) J V := by
  let g := eval w ∘ poleMap b q τ
  have hg : ContinuousOn g B :=
    (ctx.analytic h).continuousOn.comp (poleMap_continuous _ _ hq) (image_subset_iff.mp hs)
  have hb (z : ℂ) (hz : z ∈ B) : dist (g z) z < r / 2 := by
    have hm := he _ (mem_image_of_mem _ hz)
    rw [poleMap_inverse _ ht (sub_ne_zero.mp (pole_ne hq z hz))] at hm
    exact hm
  have hu (x : ℂ) (hx : x ∈ J) : x ∈ domain D (turn w) ∧ eval (turn w) x ∈ V := by
    have hi : ball x r ⊆ B := ball_subset_closedBall.trans (hk x hx)
    have hop : IsOpen (g '' ball x r) := by
      rw [show g = eval w ∘ poleMap b q τ from rfl, Set.image_comp]
      exact ctx.open_image h (poleMap_open b ht (fun hz => hq (hi hz)) isOpen_ball)
        ((image_mono hi).trans hs)
    obtain ⟨z, hz, heq⟩ := near_identity_cover hr hop (hg.mono (hk x hx))
      (fun z hz => hb z (hk x hx hz))
    have h₁ := hs (mem_image_of_mem _ (hi hz))
    obtain ⟨h₂, h₃, _⟩ := ctx.itinerary h h₁
    change eval w (poleMap b q τ z) = x at heq
    rw [← heq, h₃]
    exact ⟨h₂, hv (hi hz)⟩
  exact ⟨fun _ hx => (hu _ hx).1, fun _ hx => (hu _ hx).2⟩

end Surface
end CutOverlaps.History
