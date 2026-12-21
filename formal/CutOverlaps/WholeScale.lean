import CutOverlaps.AnchorScale

/-! After multiplying by the scale of the terminal word,
the full product has a bounded derivative and bounded inverse
secants. The same normalization controls the quadratic error. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.TestGeometry
open Components Angles Phase

variable {𝕜 A : Type*} [RCLike 𝕜] [Nonempty A] {g : A → 𝕜 → 𝕜}
    {Z : Set 𝕜} {x y z : 𝕜} {n l : ℕ} {S V C : ℝ}
    (d : Distortion.Data g Z)

def wholeCost := (2*d.maximum)*outerCost d

theorem whole_scale (G : Word A l) (hx : x ∈ Z) (hy : y ∈ Z) {a : 𝕜}
    (outer : Comparable (outerCost d) (V * ‖a‖) 1) :
    Comparable (wholeCost d)
      (‖(2:𝕜)^(Distortion.rank g x G)‖ * V * ‖a * deriv (product g G) y‖) 1 := by
  have nn := zero_le_one.trans d.large
  have p := d.normalized G hx hy
  have same : Comparable (2*d.maximum)
      (‖(2:𝕜)^(Distortion.rank g x G)‖ * ‖deriv (product g G) y‖) 1 := by
    rw [←norm_mul]
    refine ⟨by positivity,norm_nonneg _,zero_le_one,?_,p.2⟩
    exact p.1.trans (by linarith only [nn])
  have q := same.mul outer
  rw [one_mul,mul_mul_mul_comm,mul_comm ‖deriv (product g G) y‖,←norm_mul] at q
  exact q

theorem spatial (w : Word A n) (hy : y ∈ Z) (hz : z ∈ Z) (nn : 0 ≤ S)
    (scale : Comparable C (S * ‖deriv (product g w) y‖) 1) :
    Comparable (d.maximum*C) (S * ‖product g w z - product g w y‖) ‖z-y‖ := by
  have q := d.bilipschitz n (extend w) hy hz
  have h : Comparable d.maximum (dist (product g w z) (product g w y))
      (‖deriv (product g w) y‖ * dist z y) := by
    refine ⟨zero_le_one.trans d.large,dist_nonneg,mul_nonneg (norm_nonneg _) dist_nonneg,?_,q.2⟩
    rw [←mul_assoc]
    exact q.1
  rw [←dist_eq_norm,←dist_eq_norm]
  have a := h.scale nn
  rw [←mul_assoc] at a
  have b := scale.scale_right (dist_nonneg (x := z) (y := y))
  rw [one_mul] at b
  exact a.trans b

theorem linear (w : Word A n) (hy : y ∈ Z) (hz : z ∈ Z) :
    ‖product g w z - product g w y - (z-y)*deriv (product g w) y‖ ≤
      d.loss * ‖z-y‖^2 * ‖deriv (product g w) y‖ := by
  rw [←dist_eq_norm z y]
  exact d.quadratic n (extend w) hy hz

end CutOverlaps.TestGeometry
