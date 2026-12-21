import BarrierPhase.Harmonic

/-!
# A uniform margin, before imposing the boundary values

A positive sign gives a lower test and a negative sign gives an
upper test. The constant J multiplies the squared sine on the
physical interval.
-/

namespace BarrierPhase

open Real

noncomputable section

def wave (k A x : ℝ) :=
  k⁻¹ * sin (π*k*x) + A * sin (π*k*x)^2

private theorem signed_estimate {S F G C k J δ s E : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (hk : 0 < k) (hc : 0 < C) (he : 0 ≤ E)
    (hj : 0 ≤ J) (hjk : J*k ≤ 1) (hd : 0 ≤ δ) (hs : |s| = 1)
    (hF : |F - exp (-δ)*S - (δ-C*k^2)*S| ≤ E*k^3)
    (hG : |G - S^2 - 2*C*k^2*(1-2*S^2)| ≤ E*k^3)
    (hwidth : 4*C*J*k^3 ≤ s*(δ-C*k^2)) :
    (2*C*J-2*E)*k^2 ≤
      s*(k⁻¹*F + s*J*G - exp (-δ)*(k⁻¹*S + s*J*S^2)) := by
  have hb : 0 ≤ 1-exp (-δ) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr hd))
  have hs' : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  have h₁ : -(E*k^3) ≤ s * (F - exp (-δ)*S - (δ-C*k^2)*S) := by
    apply (abs_le.mp _).1
    rw [abs_mul,hs,one_mul]
    exact hF
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hG).1 hj
  have h₃ := mul_le_mul_of_nonneg_right hwidth hS
  have h₄ := mul_le_mul_of_nonneg_right hjk (show 0 ≤ E*k^3 by positivity)
  have h₅ := mul_nonneg (mul_nonneg hj hb) (sq_nonneg S)
  have h₆ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hS hS')
    (show 0 ≤ 4*C*J*k^3 by positivity)
  have hid : s*(k⁻¹*F + s*J*G - exp (-δ)*(k⁻¹*S + s*J*S^2))*k =
      s*(F-exp (-δ)*S) + k*J*(G-exp (-δ)*S^2) := by
    field_simp
    ring_nf
    rw [hs']
    ring
  apply le_of_mul_le_mul_right _ hk
  rw [hid]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hk.le,h₃,h₄,
    mul_nonneg h₅ hk.le,h₆]

namespace Step

variable {Ω : Type*} [Fintype Ω] (D : Step Ω)

theorem wave_margin {B k δ s J : ℝ} (hb : 1 ≤ B)
    (hx : ∀ i, |D.X i|+1 ≤ B)
    (hk : 0 < k) (hk' : k ≤ 1) (hj : 0 ≤ J) (hjk : J*k ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 4*D.C*k^2) (hd'' : δ ≤ 1)
    (hs : |s| = 1) (hwidth : 4*D.C*J*k^3 ≤ s*(δ-D.C*k^2))
    {x : ℝ} (hsin : 0 ≤ sin (π*k*x)) :
    (2*D.C*J - 2*D.err B)*k^2 ≤
      s*(D.Q.avg (fun i ↦ wave k (s*J) (x+D.X i-δ)) - exp (-δ)*wave k (s*J) x) := by
  have ht (i : Ω) : π*k*(x+D.X i-δ) = π*k*x + π*k*(D.X i-δ) := by ring
  simp only [wave,ht]
  rw [D.Q.add,D.Q.mul,D.Q.mul]
  exact signed_estimate hsin (sin_le_one _) hk D.C_pos (D.err_pos hb).le
    hj hjk hd hs (D.fundamental hb hx hk hk' hd hd' hd'' _)
    (D.squared_sine hb hx hk hd hd' _) hwidth

end Step

end

end BarrierPhase
