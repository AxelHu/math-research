import CutOverlaps.HistoryRechart

/-! Recover the infinitesimal real polynomial traces before passing
to the finite time executions of the real analytic package. Fast pairs
are observed only on the original compact interval E. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

variable {ι : Type*} [Finite ι] {i : ι} {Ω Δ S K E : Set ℂ}
    {φ : ι → ℂ → ℂ} {H : ℂ → ℂ} {p q : ℕ → List ι} {e : ℕ → ℝ}
    {C a b d s : ℝ}

theorem chart_alternative (fast : FastOn φ p q E C e)
    (chart : Coordinate S H) (tube : ∀ j, TubeBranch S (φ j))
    (hΔ : IsOpen Δ) (hconn : IsPreconnected Δ) (hc : IsCompact (closure Δ))
    (sub : closure Δ ⊆ S) (forward : ∀ j, MapsTo (φ j) Δ Δ)
    (hE : E ⊆ Δ) (compact : IsCompact E) (conn : IsPreconnected E)
    (real : ∀ z ∈ E, z.im = 0) (inv : ∀ j, MapsTo (φ j) E E)
    (hb : (b:ℂ) ∈ E) (hne : ∃ z ∈ E, z ≠ (b:ℂ)) (hz : H b = 0)
    (lin : ∀ z ∈ S, H (φ i z) = (a:ℂ)*H z)
    (ha : 0 < |a|) (ha' : |a| < 1) (moves : ¬ ∀ j, φ j b = b) :
    (∀ j, ProjectiveOn (H '' Δ) (reindex Δ H φ j)) ∨
      AllTraces (H '' Δ) (reindex Δ H φ) := by
  have sub' := subset_closure.trans sub
  have ch := chart.restrict sub' hΔ
  have step (j : ι) : Branch Δ (φ j) :=
    ⟨(tube j).analytic.mono sub',forward j,fun z h => (tube j).noncritical z (sub' h),
      fun x hx => (tube j).real x (sub' hx)⟩
  obtain ⟨κ,hκ,lo⟩ := rechart_bound i chart tube hΔ hc sub ⟨_,hE hb⟩
  obtain ⟨_,hf⟩ := fast.rechart ch hE compact forward inv
  have zero : (0:ℂ) ∈ H '' E := ⟨b,hb,hz⟩
  have other : ∃ z ∈ H '' E, z ≠ (0:ℂ) := by
    obtain ⟨z,hzi,ne⟩ := hne
    exact ⟨H z,mem_image_of_mem _ hzi,fun eq =>
      ne (ch.injective (hE hzi) (hE hb) (eq.trans hz.symm))⟩
  have linear (z : ℂ) (h : z ∈ H '' Δ) : reindex Δ H φ i z = (a:ℂ)*z := by
    obtain ⟨x,hx,rfl⟩ := h
    rw [reindex,ch.rechart_at _ hx,lin x (sub' hx)]
  have nonfixed : ¬ ∀ j, reindex Δ H φ j 0 = 0 := by
    intro fixed
    apply moves
    intro j
    have hj := fixed j
    rw [← hz,reindex,ch.rechart_at _ (hE hb)] at hj
    exact ch.injective (forward j (hE hb)) (hE hb) hj
  have result := hf.convex_alternative (i := i) (ch.image_convex hE conn real)
    zero other (image_mono hE) (ch.image_open (Subset.refl _) hΔ)
    (hconn.image H ch.analytic.continuousOn)
    (chart.image_bounded hc sub) (fun j => ch.branch_rechart (step j)) hκ lo
    linear ha ha' nonfixed
  exact result.imp_right And.left

end CutOverlaps.History
