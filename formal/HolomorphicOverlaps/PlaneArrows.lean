import HolomorphicOverlaps.PlaneChain

/-!
# Genuine arrows on all allowed disks and their reversed lists

Half the geometric enlargement is kept for the inputs, the other
half absorbs the error of the representative from the identity.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set Metric Filter Topology

variable {ι κ U X Y : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ}
  {S : X → ℂ → ℂ} {R : Y → ℂ → ℂ} {f : U → PartialEquiv Y X}
  {ε B δ η e a : ℝ} {m : ℕ} {c : Coding ι U m}
  {A : Layout κ} {b : κ → κ} {W : κ → List (Packet ι)}

def CloseOn (D : Set ℂ) (R : Y → ℂ → ℂ) (η : ℝ) : Prop :=
  ∀ y x, x ∈ D → ‖R y x - x‖ ≤ η

theorem GuardDomain.radius (h : GuardDomain Ω D L φ) {e : ℝ} (he : 0 < e) :
    ∃ η > 0, η ≤ e / 2 ∧ ∀ y ∈ D, closedBall y η ⊆ L := by
  have hc := h.compact.of_isClosed_subset isClosed_closure
    (h.buffer.trans interior_subset)
  obtain ⟨r, hr, hs⟩ := hc.exists_cthickening_subset_open isOpen_interior h.buffer
  refine ⟨min r (e / 2), by positivity, min_le_right _ _, ?_⟩
  intro y hy x hx
  exact interior_subset (hs (mem_cthickening_of_dist_le x y r _ (subset_closure hy)
    ((mem_closedBall.mp hx).trans (min_le_left _ _))))

namespace Packet

def graph (W : κ → List (Packet ι)) (c : Coding ι U m) (f : U → PartialEquiv Y X)
    (s : κ) := travel f (reports c (W s))

lemma DiskAction.symmetry (h : DiskAction Ω φ D L δ m A b e a W)
    (c : Coding ι U m) (f : U → PartialEquiv Y X) (s : κ) :
    graph W c f (b s) = (graph W c f s).symm := by
  rw [graph, h.inverse, travel_turn]
  rfl

theorem DiskAction.transport (h : DiskAction Ω φ D L δ m A b e a W)
    (hd : D ⊆ L) (hs : Secants L (c.map φ) B) (hw : Witness D L (c.map φ) f S R ε)
    (hr : CloseOn D R η) (hη : 0 ≤ η) (he : η ≤ e / 2) (s : κ) {y : Y}
    (hy : y ∈ (graph W c f s).source) {x : ℂ} (hx : x ∈ A.allowed (b s) (e / 2)) :
    ‖R (graph W c f s y) (eval (W s) x) - eval (W s) (R y x)‖ ≤
      cost B ^ (W s).length * ε := by
  have hu := (h.disks s).inside
  have hx' : x ∈ domain D (W s) := hu (A.allowed_mono _ (by linarith) hx)
  have hk : Keeps D (steps (W s)) x := hx'
  have hy' : R y x ∈ closedBall x (e / 2) := by
    rw [mem_closedBall, dist_eq_norm]
    exact (hr y x hk.start).trans he
  have hz := A.allowed_thicken _ hx _ hy'
  rw [add_halves] at hz
  have hb := (h.words s).error hd hs hw (y := y) hy hx' (hu hz)
  rw [sub_self, norm_zero, add_zero] at hb
  exact (le_add_of_nonneg_left hw.nonneg).trans hb

end Packet
end HolomorphicOverlaps
