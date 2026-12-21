import CutOverlaps.AnchorDistortion

/-! Two approximated values and a common terminal block
control the entire true product on the invariant domain. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Anchor
open Components TestGeometry

variable {A 𝕜 : Type*} [RCLike 𝕜] {g : A → 𝕜 → 𝕜} {I : Set 𝕜}
    {a b : 𝕜} (d : Distortion.Data g I)

theorem pair (ha : a ∈ I) (hb : b ∈ I) (sep : b ≠ a) {k m : ℕ} {x y : Path A}
    {E : ℝ} (same : block 0 m (shift k x) = block 0 m (shift k y))
    (one : dist (composeMaps g (k+m) x a) (composeMaps g (k+m) y a) ≤ E)
    (two : dist (composeMaps g (k+m) x b) (composeMaps g (k+m) y b) ≤ E)
    (left : curvature d * d.ρ^m * ‖deriv (composeMaps g (k+m) x) a‖ ≤ E)
    (right : curvature d * d.ρ^m * ‖deriv (composeMaps g (k+m) y) a‖ ≤ E) :
    ∀ z ∈ I, dist (composeMaps g (k+m) x z) (composeMaps g (k+m) y z) ≤
      (3+4*amplification d a b)*E := by
  intro z hz
  let V := composeMaps g m (shift k x)
  have inside (w : 𝕜) (h : w = b ∨ w = z) : w ∈ I :=
    h.elim (fun eq => eq.symm ▸ hb) (fun eq => eq.symm ▸ hz)
  refine chord _ _ V a b z (deriv (composeMaps g k x) (V a))
    (deriv (composeMaps g k y) (V a)) (amplification_nn d _ _) one two
    (chord_ratio d ha hb sep hz m (shift k x)) ?_ ?_
  · exact fun w h => (suffix_remainder d ha (inside w h) k m x).trans left
  intro w h
  unfold V
  rw [maps_agree g m same]
  exact (suffix_remainder d ha (inside w h) k m y).trans right

end CutOverlaps.Anchor
