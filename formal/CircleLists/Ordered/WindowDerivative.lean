import CircleLists.Ordered.RadialWindow

/-! The multiplier derivative in the actual operator norm on vector-valued L². -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ν : Measure ℝ)

theorem factor_error {u v w : Factor} {t D : ℝ} (hd : 0 ≤ D)
    (h : ∀ r, |u.value r - v.value r - t*(w.value r * v.value r)| ≤ D) :
    ‖mulOp (E:=E) ν u - mulOp ν v - (t:ℂ) • ((mulOp ν w).comp (mulOp ν v))‖ ≤ D := by
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro x
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  let a := mulOp ν u x
  let b := mulOp ν v x
  let c := mulOp ν w b
  filter_upwards [Lp.coeFn_sub (a-b) ((t:ℂ) • c),Lp.coeFn_sub a b,
      Lp.coeFn_smul (t:ℂ) c,mul_rep ν u x,mul_rep ν v x,mul_rep ν w b]
      with r hs hf ht hu hv hw
  change ‖(a-b-(t:ℂ) • c) r‖ ≤ _
  change a r = _ at hu
  change b r = _ at hv
  change c r = _ at hw
  rw [hs,Pi.sub_apply,hf,ht,Pi.sub_apply,Pi.smul_apply,hu,hw,hv,smul_smul,smul_smul,
    ←sub_smul,←sub_smul,←Complex.ofReal_sub,←Complex.ofReal_mul,←Complex.ofReal_mul,
    ←Complex.ofReal_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_assoc t]
  exact mul_le_mul_of_nonneg_right (h r) (norm_nonneg _)

theorem operator_error {a : ℝ} (ha : |a| ≤ 1) (t h : ℝ) :
    ‖mulOp (E:=E) ν (window a (t+h)) - mulOp ν (window a t) -
      (h:ℂ) • ((mulOp ν (speed a t)).comp (mulOp ν (window a t)))‖ ≤ h^2 :=
  factor_error ν (sq_nonneg h) (window_error ha t h)

end Radial

end CircleLists.Ordered
