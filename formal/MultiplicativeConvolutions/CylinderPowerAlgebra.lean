import MultiplicativeConvolutions.TrueBandKernel
/-! Cancel the retained Fourier energy with the squared annular gain before any cylinder averaging. -/
noncomputable section
namespace MultiplicativeConvolutions.CylinderPowerAlgebra
open scoped ENNReal
theorem cancel_energy {R ε δ V W C : ℝ} (hR : 0<R) (hV : 0≤V) (hC : 0≤C) :
    (ENNReal.ofReal V*ENNReal.ofReal (W^2*(R^(-δ))^2)*ENNReal.ofReal (C*R^ε))^(1/2:ℝ)=
      ENNReal.ofReal ((V*W^2*C)^(1/2:ℝ)*R^(-δ+ε/2)) := by
  rw [←ENNReal.ofReal_mul hV,←ENNReal.ofReal_mul (mul_nonneg hV (mul_nonneg (sq_nonneg _) (sq_nonneg _))),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  have E : (R^(-δ))^(2:ℕ)*R^ε=R^(-δ*2+ε) := by
    rw [←Real.rpow_mul_natCast hR.le,←Real.rpow_add hR];norm_num
  have H : V*(W^2*(R^(-δ))^2)*(C*R^ε)=(V*W^2*C)*R^(-δ*2+ε) := by rw [←E];ring
  rw [H,Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le _),←Real.rpow_mul hR.le]
  congr 3
  ring
end MultiplicativeConvolutions.CylinderPowerAlgebra
