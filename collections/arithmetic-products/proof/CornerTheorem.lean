import CornerAngles

/-!
# Critical measure of the projections of the four-corner Cantor dust

All statements below take the ratio as the only geometric input. In
particular the intermediate intersection and visibility hypotheses have
been proved. Angles parameterize the projective line up to one direction.
-/
noncomputable section
namespace CornerProjection
open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped ENNReal NNReal MeasureTheory

namespace Ratio

variable (p : Ratio)

theorem collision_length : volume p.collisions = 0 ↔ p.d ≤ 1/9 :=
  p.directions_iff p.ninth

theorem exceptional : ∀ᵐ t : ℝ, p.critical t = 0 ↔ t ∈ p.collisions :=
  p.zero_directions p.intersections

theorem sharp_slopes : (∀ᵐ t : ℝ, 0 < p.critical t) ↔ p.d ≤ 1/9 :=
  p.classification p.ninth p.intersections

theorem sharp_angles :
    (∀ᵐ θ ∂(volume.restrict angles), 0 < p.angular θ) ↔ p.d ≤ 1/9 :=
  p.angular_positivity.trans p.sharp_slopes

theorem angular_vanishing :
    (∀ᵐ θ ∂(volume.restrict angles), p.angular θ = 0) ↔
    (∀ᵐ t : ℝ, p.critical t = 0) := by
  rw [← charts_ae (fun t => p.critical t = 0)]
  apply eventually_congr
  filter_upwards [ae_restrict_mem (show MeasurableSet angles from measurableSet_Ioo)] with θ hθ
  exact p.angular_zero hθ

theorem last_angle (hd : p.d = 1/4) : ∀ᵐ θ ∂(volume.restrict angles), p.angular θ = 0 :=
  p.angular_vanishing.mpr (p.quarter_ae_zero p.intersections hd)

theorem mixed (hd : 1/9 < p.d) (hu : p.d < 1/4) :
    0 < volume {t : ℝ | p.critical t = 0} ∧ 0 < volume {t : ℝ | 0 < p.critical t} :=
  p.both_positive p.intersections hd hu

theorem mixed_angles (hd : 1/9 < p.d) (hu : p.d < 1/4) :
    0 < volume.restrict angles {θ | p.angular θ = 0} ∧
    0 < volume.restrict angles {θ | 0 < p.angular θ} := by
  constructor
  · by_contra! h
    apply hd.not_ge
    apply p.sharp_angles.mp
    rw [ae_iff]
    simpa only [not_lt,nonpos_iff_eq_zero] using nonpos_iff_eq_zero.mp h
  · by_contra! h
    have ha : ∀ᵐ θ ∂(volume.restrict angles), p.angular θ = 0 := by
      rw [ae_iff]
      simpa only [← pos_iff_ne_zero] using nonpos_iff_eq_zero.mp h
    have ht := p.angular_vanishing.mp ha
    rw [ae_iff] at ht
    exact (p.positive_interval hu).ne' (by simpa only [← pos_iff_ne_zero] using ht)

end Ratio
end CornerProjection
