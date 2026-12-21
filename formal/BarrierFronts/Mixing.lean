import BarrierFronts.Ground

/-!
# A transition between ordered Riccati solutions

The coefficient bound on the transition is pointwise. The result
therefore applies at every differentiability point of a Lipschitz
interpolation.
-/

namespace BarrierFronts.Periodic

noncomputable section

def mix (u v l : ℝ → ℝ) (z : ℝ) :=
  (1-l z) * u z + l z * v z

theorem mix_identity {u v l : ℝ → ℝ} {p b z l' : ℝ}
    (hu : HasDerivAt u ((b-p*u z^2)/2) z)
    (hv : HasDerivAt v ((b-p*v z^2)/2) z)
    (hl : HasDerivAt l l' z) :
    2 * deriv (mix u v l) z + p * mix u v l z ^ 2 - b =
      2 * l' * (v z-u z) - p * l z * (1-l z) * (v z-u z)^2 := by
  have h := (((hasDerivAt_const z (1:ℝ)).sub hl).mul hu).add (hl.mul hv)
  have hd : deriv (mix u v l) z = _ := h.deriv
  rw [hd,mix]
  simp only [Pi.sub_apply]
  ring

theorem mix_margin {u v l : ℝ → ℝ} {p b z l' ε : ℝ}
    (hu : HasDerivAt u ((b-p*u z^2)/2) z)
    (hv : HasDerivAt v ((b-p*v z^2)/2) z)
    (hl : HasDerivAt l l' z)
    (hp : 0 ≤ p) (hgap : u z ≤ v z) (hmin : ε ≤ l z) (hmax : l z ≤ 1)
    (hspeed : 4*l' ≤ ε*p*(v z-u z)*(1-l z)) :
    2 * deriv (mix u v l) z + p * mix u v l z ^ 2 - b ≤
      -(p * ε * (1-l z) * (v z-u z)^2)/2 := by
  rw [mix_identity hu hv hl]
  have h₁ := mul_le_mul_of_nonneg_right hspeed (sub_nonneg.mpr hgap)
  have h₂ := mul_le_mul_of_nonneg_right hmin
    (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hmax)) (sq_nonneg (v z-u z)))
  linarith only [h₁,h₂]

end

end BarrierFronts.Periodic
