import CutOverlaps.ScaleWindow

/-! A compatible terminal word in a genuine grid test supplies
a two-sided distance estimate and a linearized equation. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.TestGeometry.Window
open Components Angles Phase Amplitude

variable {𝕜 A : Type*} [RCLike 𝕜] [Nonempty A] {g : A → 𝕜 → 𝕜}
    {Z : Set 𝕜} {n l j k L M : ℕ} {x y z : 𝕜} {V C t : ℝ}
    {d : Distortion.Data g Z} {W : Word A n} {F : 𝕜 → 𝕜}
    (h : Window d x W F V C t j L k M)

include h in
theorem proposal (G : Word A l) (hy : y ∈ Z) (hz : z ∈ Z)
    (depth : Distortion.rank g x G+L ≤ j)
    (fit : ‖product g W (product g G z) - product g W (product g G y) -
      F (product g G y)‖ ≤ 2*period M) :
    Test ((2:𝕜)^(Distortion.rank g x G)) (deriv (product g W) (product g G y))
      (deriv (product g G) y) (z-y) (F (product g G y))
      (product g W (product g G z) - product g W (product g G y))
      C (period (j-Distortion.rank g x G)) (tolerance (t*L)) (period L) V := by
  have gy : product g G y ∈ Z := compose_invariant d.forward _ (extend G) hy
  have le : Distortion.rank g x G ≤ j := by omega
  have bounds := h.shifted le gy
  have errors := h.error le fit
  have whole := whole_scale d G h.mem hy (h.outer _ gy)
  obtain ⟨w,eq⟩ := join g W G
  have der : deriv (product g w) y =
      deriv (product g W) (product g G y)*deriv (product g G) y := by
    rw [eq,comp_deriv d _ _ hy]
  have up := (whole.mono h.constants.whole).upper
  rw [mul_one] at up
  rw [←der] at whole
  have dist := (spatial d w hy hz (mul_nonneg (norm_nonneg _) h.pos) whole).mono
    h.constants.spatial
  have lin := linear d w hy hz
  rw [der] at lin
  simp only [eq,Function.comp_apply] at dist lin
  have band : period L ≤ 1 := by
    simpa only [period,tolerance_nat,pow_zero] using mesh_mono (Nat.zero_le L)
  refine ⟨h.constants.big,(period_pos _).le,mesh_mono (by omega),band,h.pos,
    h.inverse gy,up,bounds.2,bounds.1,dist.upper,dist.lower,errors.1,errors.2,?_⟩
  exact lin.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.constants.loss (sq_nonneg _)) (norm_nonneg _))

end CutOverlaps.TestGeometry.Window
