import PeakFlat.RealOrbitExpansion
import PeakFlat.PeriodicEdgesFromTraces
import PeakFlat.ClockFrequencyOrbit

/-! The genuine neutral clock lags are real exponential sums with all
bases of modulus equal to the inverse clock contraction. -/
noncomputable section
namespace PeakFlat.ClockLagExponentialSum
open Finset PeakFlat.ClockFrequencyOrbit PeakFlat.DiscreteClockWords
  PeakFlat.PeriodicEdgesFromTraces PeakFlat.RealOrbitExpansion
open scoped RealInnerProductSpace
variable {V G : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem left_inverse_adjoint (rep : G→* (V→L[ℝ] V)) (A : G) (x : V) :
    (rep A).adjoint ((rep A⁻¹).adjoint x)=x := by
  have H : (rep A).adjoint ((rep A⁻¹).adjoint x)=(rep (A⁻¹*A)).adjoint x := by
    rw [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp]
    rfl
  rw [inv_mul_cancel,map_one] at H
  simpa only [ContinuousLinearMap.one_def,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply] using H

def normalizedClockInverse (rep : G→* (V→L[ℝ] V)) (A : G) {r : ℝ} (hr : 0<r)
    (hR : ∀ x,‖(rep A).adjoint x‖=r*‖x‖) : V ≃ₗᵢ[ℝ] V where
  toLinearEquiv :=
    { toFun := fun x=>r • (rep A⁻¹).adjoint x
      invFun := fun x=>r⁻¹ • (rep A).adjoint x
      left_inv := by
        intro x
        dsimp only
        rw [map_smul,smul_smul,inv_mul_cancel₀ hr.ne',one_smul,left_inverse_adjoint]
      right_inv := by
        intro x
        dsimp only
        rw [map_smul,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
        simpa only [inv_inv] using left_inverse_adjoint rep A⁻¹ x
      map_add' := by intro x y; simp only [map_add,smul_add]
      map_smul' := by
        intro s x
        change r • (rep A⁻¹).adjoint (s • x)=s • (r • (rep A⁻¹).adjoint x)
        simp only [map_smul,smul_comm r s] }
  norm_map' := by
    intro x
    change ‖r • (rep A⁻¹).adjoint x‖=‖x‖
    rw [norm_smul,Real.norm_of_nonneg hr.le,inverse_shift_norm rep A hr hR,←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

private theorem pow_adjoint_iterate (rep : G→* (V→L[ℝ] V)) (A : G) (n : ℕ) (x : V) :
    (rep (A^n)).adjoint x=((fun y=>(rep A).adjoint y)^[n]) x := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [pow_succ,map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply,Function.iterate_succ_apply',ih]

private theorem clock_inverse_eq_scaled (rep : G→* (V→L[ℝ] V)) (A : G) {r : ℝ} (hr : 0<r)
    (hR : ∀ x,‖(rep A).adjoint x‖=r*‖x‖) (x : V) :
    (rep A⁻¹).adjoint x=r⁻¹ • (normalizedClockInverse rep A hr hR) x := by
  change (rep A⁻¹).adjoint x=r⁻¹ • (r • (rep A⁻¹).adjoint x)
  rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

theorem clock_inner_exponential_sum (rep : G→* (V→L[ℝ] V)) (A : G) (v b : V)
    (clk : G→ℤ) (k : K clk) {r : ℝ} (hr : 0<r)
    (hR : ∀ x,‖(rep A).adjoint x‖=r*‖x‖) :
    ∃ (N : ℕ) (c z : Fin N→ℂ),(∀ i,‖z i‖=r⁻¹) ∧
      ∀ n : ℕ,(inner ℝ b (omega rep A v clk n k):ℂ)=∑ i,c i*(z i)^n := by
  obtain ⟨N,c,z,hZ,H⟩ := real_scaled_orthogonal_expansion
    (normalizedClockInverse rep A hr hR) r⁻¹ (inv_nonneg.mpr hr.le) v (rep k.val b)
  refine ⟨N,c,z,hZ,fun n=>?_⟩
  rw [omega,map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply,(rep k.val).adjoint_inner_right,zpow_neg,zpow_natCast,←inv_pow,
    pow_adjoint_iterate]
  have hF : (fun y=>(rep A⁻¹).adjoint y)=(fun y=>r⁻¹ • (normalizedClockInverse rep A hr hR) y) :=
    funext (clock_inverse_eq_scaled rep A hr hR)
  rw [hF,H]

theorem clock_lag_exponential_sum {I : Type*} (rep : G→* (V→L[ℝ] V)) (A : G) (v : V)
    (b : I→V) (clk : G→ℤ) (k : K clk) (i : I) (L : ℕ) {r : ℝ} (hr : 0<r)
    (hR : ∀ x,‖(rep A).adjoint x‖=r*‖x‖) :
    ∃ (N : ℕ) (c z : Fin N→ℂ),(∀ i,‖z i‖=r⁻¹) ∧
      ∀ n : ℕ,(phaseLag (omega rep A v clk) b L k i n:ℂ)=∑ j,c j*(z j)^n := by
  obtain ⟨N,c,z,hZ,H⟩ := clock_inner_exponential_sum rep A v (b i) clk k hr hR
  refine ⟨N,fun j=>c j*(1-z j^L),z,hZ,fun n=>?_⟩
  rw [phaseLag,Complex.ofReal_sub,H n,←Int.natCast_add,H (n+L),←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring

#print axioms clock_lag_exponential_sum
end PeakFlat.ClockLagExponentialSum
