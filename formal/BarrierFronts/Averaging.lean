import BarrierFronts.Ground

/-!
# A two-sided periodic averaging step

The two primitives have derivatives p - 1 and 1 / p - m at z.
The first choice cancels the variable coefficient of the square.
The second changes the coupling constant from κ to κm.
-/

namespace BarrierFronts.Periodic

noncomputable section

def correction (A E q f : ℝ → ℝ) (κ z : ℝ) : ℝ :=
  (A z * f z ^ 2 + κ * E z * q z) / 2

def residual (σ c A κ E q' x x' h : ℝ) : ℝ :=
  σ * (2 * A * x * x' + κ * E * q') + c * (2 * σ * x * h + h ^ 2)

theorem correction_derivative {A E q f : ℝ → ℝ} {p m q' x' z : ℝ}
    (κ : ℝ) (ha : HasDerivAt A (p-1) z)
    (he : HasDerivAt E (p⁻¹-m) z)
    (hq : HasDerivAt q q' z) (hf : HasDerivAt f x' z) :
    HasDerivAt (correction A E q f κ)
      (((p-1) * f z ^ 2 + 2*A z*f z*x' + κ*(p⁻¹-m)*q z + κ*E z*q')/2) z := by
  have h := ((ha.mul (hf.pow 2)).add ((he.const_mul κ).mul hq)).div_const 2
  convert h using 1
  rw [Pi.pow_apply]
  ring

theorem forward_average {A E q v : ℝ → ℝ} {p m q' v' z : ℝ}
    (κ : ℝ) (ha : HasDerivAt A (p-1) z) (he : HasDerivAt E (p⁻¹-m) z)
    (hq : HasDerivAt q q' z) (hv : HasDerivAt v v' z) :
    let u := v + correction A E q v κ
    2 * deriv u z + u z ^ 2 + κ*m*q z =
      2*v' + p*v z^2 + κ*p⁻¹*q z +
        residual 1 1 (A z) κ (E z) q' (v z) v' (correction A E q v κ z) := by
  dsimp only
  rw [(hv.add (correction_derivative κ ha he hq hv)).deriv, Pi.add_apply, residual]
  ring

theorem reverse_average {A E q u : ℝ → ℝ} {p m q' u' z : ℝ}
    (κ : ℝ) (ha : HasDerivAt A (p-1) z) (he : HasDerivAt E (p⁻¹-m) z)
    (hq : HasDerivAt q q' z) (hu : HasDerivAt u u' z) :
    let v := u - correction A E q u κ
    2 * deriv v z + p * v z ^ 2 + κ*p⁻¹*q z =
      2*u' + u z^2 + κ*m*q z +
        residual (-1) p (A z) κ (E z) q' (u z) u' (correction A E q u κ z) := by
  dsimp only
  rw [(hu.sub (correction_derivative κ ha he hq hu)).deriv, Pi.sub_apply, residual]
  ring

end

end BarrierFronts.Periodic
