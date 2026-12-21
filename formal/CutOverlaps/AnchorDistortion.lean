import CutOverlaps.AnchorChord

/-! The normalized position of any third suffix image is bounded
relative to the two anchor images. The error of the chord is paid
by the actual product derivative times the suffix contraction. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Anchor
open Components TestGeometry

variable {A 𝕜 : Type*} [RCLike 𝕜] {g : A → 𝕜 → 𝕜} {I : Set 𝕜}
    {a b z : 𝕜} (d : Distortion.Data g I)

def amplification (a b : 𝕜) := d.maximum^2 * Metric.diam I / dist b a

theorem amplification_nn (a b : 𝕜) : 0 ≤ amplification d a b :=
  div_nonneg (mul_nonneg (sq_nonneg _) Metric.diam_nonneg) dist_nonneg

def curvature := d.loss * (d.maximum*Metric.diam I)^2

theorem curvature_nn : 0 ≤ curvature d := mul_nonneg d.loss_nn (sq_nonneg _)

theorem chord_ratio (ha : a ∈ I) (hb : b ∈ I) (sep : b ≠ a) (hz : z ∈ I)
    (m : ℕ) (x : Path A) :
    dist (composeMaps g m x z) (composeMaps g m x a) ≤
      amplification d a b * dist (composeMaps g m x b) (composeMaps g m x a) := by
  have far := (d.bilipschitz m x ha hz).1.trans
    (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem d.compact.isBounded hz ha)
      (mul_nonneg (zero_le_one.trans d.large) (norm_nonneg _)))
  refine far.trans ?_
  unfold amplification
  rw [div_mul_eq_mul_div,le_div_iff₀ (dist_pos.mpr sep)]
  have price := mul_le_mul_of_nonneg_left (d.bilipschitz m x ha hb).2
    (mul_nonneg (zero_le_one.trans d.large) (Metric.diam_nonneg (s := I)))
  linarith only [price]

theorem suffix_remainder (ha : a ∈ I) (hz : z ∈ I) (k m : ℕ) (x : Path A) :
    let P := composeMaps g (k+m) x
    let U := composeMaps g k x
    let V := composeMaps g m (shift k x)
    ‖P z - P a - (V z-V a)*deriv U (V a)‖ ≤
      curvature d * d.ρ^m * ‖deriv P a‖ := by
  let U := composeMaps g k x
  let V := composeMaps g m (shift k x)
  have inside : MapsTo V I I := compose_invariant d.forward m _
  have first : DifferentiableAt 𝕜 U (V a) := d.derivative _ _ (inside ha)
  have last : DifferentiableAt 𝕜 V a := d.derivative _ _ ha
  rw [compose_add]
  change ‖U (V z) - U (V a) - (V z-V a)*deriv U (V a)‖ ≤
    curvature d * d.ρ^m * ‖deriv (U ∘ V) a‖
  rw [deriv_comp a first last,norm_mul]
  have size : dist (V z) (V a) ≤ d.maximum * ‖deriv V a‖ * Metric.diam I :=
    (d.bilipschitz m (shift k x) ha hz).1.trans
      (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem d.compact.isBounded hz ha)
        (mul_nonneg (zero_le_one.trans d.large) (norm_nonneg _)))
  refine (d.quadratic k x (inside ha) (inside hz)).trans ?_
  have sq := pow_le_pow_left₀ dist_nonneg size 2
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq d.loss_nn)
    (norm_nonneg _)).trans ?_
  have decay : ‖deriv V a‖ ≤ d.ρ^m := d.derivative_upper _ _ ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left decay (curvature_nn d)) (by positivity))
  exact le_of_eq (by unfold curvature U; ring)

end CutOverlaps.Anchor
