import HolomorphicOverlaps.PlaneInversion

/-!
# Realizing a Möbius map with a pole outside the input compactum

The real positive parameter gives negative real residue. This already
suffices for any of the prescribed source and target disk centers.
Neither the position of the compact set nor the pole is restricted to
a half-plane.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

def poleMap (q b : ℂ) (τ : ℝ) (z : ℂ) : ℂ := q + τ * reciprocalAt b z

variable {ι : Type*} {Ω D L J : Set ℂ} {φ : ι → ℂ → ℂ}
  {p q b z : ℂ} {τ R : ℝ}

lemma poleMap_formula (q b z : ℂ) (τ : ℝ) :
    poleMap q b τ z = q + τ / (b - z) := by
  simp [poleMap, reciprocalAt, div_eq_mul_inv]

lemma poleMap_ne (q : ℂ) (ht : 0 < τ) (hz : b ≠ z) : poleMap q b τ z ≠ q := by
  rw [poleMap_formula]
  exact add_ne_left.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
    (sub_ne_zero.mpr hz))

lemma poleMap_inverse (q : ℂ) (ht : 0 < τ) (hz : b ≠ z) :
    poleMap b q τ (poleMap q b τ z) = z := by
  have hn := Complex.ofReal_ne_zero.mpr ht.ne'
  have hm := sub_ne_zero.mpr hz
  rw [poleMap_formula, poleMap_formula]
  simp only [sub_add_cancel_left]
  field_simp
  ring

lemma poleMap_continuous (q : ℂ) (τ : ℝ) (hb : b ∉ J) :
    ContinuousOn (poleMap q b τ) J :=
  continuousOn_const.add (continuousOn_const.mul (pole_continuous hb))

lemma poleMap_distance (q : ℂ) (ht : 0 < τ) (b z : ℂ) :
    dist (poleMap q b τ z) q = τ / dist z b := by
  rw [poleMap_formula, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht, dist_comm, dist_eq_norm]

lemma FreeMotion.pole_map (q : ℂ) (hc : IsCompact J) (hs : IsPreconnected Jᶜ)
    (hb : b ∉ J) (ht : 0 < τ) : FreeMotion J (poleMap q b τ) := by
  have h₁ := FreeMotion.reciprocal hc hs hb
  have hu := pole_continuous hb
  have h₂ := (FreeMotion.dilate (hc.image_of_continuousOn hu) ht).after h₁ hc hu
  have hv : ContinuousOn ((fun z => (τ : ℂ) * z) ∘ reciprocalAt b) J :=
    continuousOn_const.mul hu
  exact (FreeMotion.shift (hc.image_of_continuousOn hv) q).after h₂ hc hv

theorem Stage.fractional (ctx : Stage Ω φ D L) (hp : p ∈ D) (hd : closedBall p R ⊆ D)
    (hc : IsCompact J) (hs : IsPreconnected Jᶜ) (hb : b ∉ J) (ht : 0 < τ)
    (h₀ : J ⊆ closedBall p R) (h₁ : MapsTo (poleMap q b τ) J (closedBall p R)) :
    Reach Ω φ D L J (poleMap q b τ) :=
  (FreeMotion.pole_map q hc hs hb ht).realize ctx hp hd hc (poleMap_continuous q τ hb) h₀ h₁

end HolomorphicOverlaps
