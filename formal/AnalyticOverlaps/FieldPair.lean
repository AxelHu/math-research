import AnalyticOverlaps.FieldZoom

/-!
# Two branch identities and the common translation parameter

P and Q need only satisfy the exact identity P(x + W(x)) = Q(x) on
the image of the enlarged disk. For univalent words this identity
identifies the constructed maps with the prescribed local quotients.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Function

structure InversePair (P Q U V : ℂ → ℂ) (R θ : ℝ) (τ : ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ U (closedBall 0 R)
  analyticRev : AnalyticOnNhd ℂ V (closedBall 0 R)
  inside : MapsTo U (closedBall 0 R) (ball 0 (2 * R))
  insideRev : MapsTo V (closedBall 0 R) (ball 0 (2 * R))
  forward : ∀ z ∈ closedBall 0 R, P (U z) = Q z
  backward : ∀ z ∈ closedBall 0 R, Q (V z) = P z
  relative : ∀ z ∈ closedBall 0 R, ‖(U z - z) / τ - 1‖ ≤ 9 * θ
  relativeRev : ∀ z ∈ closedBall 0 R, ‖(V z - z) / (-τ) - 1‖ ≤ 9 * θ
  displacement : ∀ z ∈ closedBall 0 R, ‖U z - z‖ ≤ 2 * ‖τ‖
  displacementRev : ∀ z ∈ closedBall 0 R, ‖V z - z‖ ≤ 2 * ‖τ‖
  leftInv : LeftInvOn V U (closedBall 0 (R / 2))
  rightInv : LeftInvOn U V (closedBall 0 (R / 2))

variable {P Q G W : ℂ → ℂ} {R θ D : ℝ} {c : ℂ}

theorem Zoom.make_pair (h : Zoom G R θ c)
    (hw : LogControl W (G 0) (4 * R * ‖c‖) D)
    (hsmall : 2 * D * (4 * R * ‖c‖) ≤ θ) (hne : W (G 0) ≠ 0)
    (ht : ‖W (G 0) / c‖ ≤ R / 8)
    (heq : ∀ z ∈ closedBall 0 (2 * R), P (G z + W (G z)) = Q (G z)) :
    (∀ z ∈ closedBall 0 (2 * R), ‖W (G z) / W (G 0) - 1‖ ≤ θ) ∧
    ∃ U V, InversePair (P ∘ G) (Q ∘ G) U V R θ (W (G 0) / c) := by
  have he : θ ≤ 1 := by linarith [h.small]
  refine ⟨fun _ hz => hw.relative hsmall he hne (h.image hz), ?_⟩
  have hc := norm_pos_iff.mpr h.scale
  have ht' := ht
  rw [norm_div, div_le_iff₀ hc] at ht'
  have hb : ‖W (G 0)‖ ≤ 4 * R * ‖c‖ :=
    ht'.trans (mul_le_mul_of_nonneg_right (by linarith [h.radius]) hc.le)
  let f := normalize G c
  let g := normalize (perturb G W) c
  let τ := W (G 0) / c
  have hτ : τ ≠ 0 := div_ne_zero hne h.scale
  have hf : Chart f R (3 * θ) := h.chart
  have hg : Chart g R (3 * θ) := h.perturbed_chart hw hsmall hb
  have hgap (z : ℂ) (hz : z ∈ closedBall 0 R) : ‖g z - f z - τ‖ ≤ 3 * θ * ‖τ‖ := by
    have hv := (hw.variation (hsmall.trans he) _ (h.image (hf.enlarge hz))).2
    have hb' : ‖W (G z) - W (G 0)‖ ≤ 3 * θ * ‖W (G 0)‖ :=
      hv.trans (mul_le_mul_of_nonneg_right (by linarith [h.nonneg]) (norm_nonneg _))
    have hi : g z - f z - τ = (W (G z) - W (G 0)) / c := by
      dsimp [g, f, τ, normalize, perturb]
      ring
    rw [hi, norm_div, show τ = W (G 0) / c from rfl, norm_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hb' hc.le
  obtain ⟨hu, hv⟩ := hf.both hg ht hgap
  refine ⟨compareOn f g R, compareOn g f R, hu.analytic, hv.analytic, hu.inside, hv.inside,
    ?_, ?_, ?_, ?_, hu.displacement, ?_, hu.inverse hv hg ht,
    hv.inverse (by simpa using hu) hf (by simpa using ht)⟩
  · intro z hz
    have he : G (compareOn f g R z) = G z + W (G z) :=
      (div_left_inj' h.scale).mp (hu.equation z hz)
    exact (congrArg P he).trans (heq z (hf.enlarge hz))
  · intro z hz
    let v := compareOn g f R z
    have he : G v + W (G v) = G z := (div_left_inj' h.scale).mp (hv.equation z hz)
    exact (heq v (ball_subset_closedBall (hv.inside hz))).symm.trans (congrArg P he)
  · intro z hz
    exact (hu.relative hτ hz).trans (by linarith)
  · intro z hz
    exact (hv.relative (neg_ne_zero.mpr hτ) hz).trans (by linarith)
  · intro z hz
    simpa using hv.displacement z hz

end AnalyticOverlaps.Field
