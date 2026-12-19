import PeakFlat.DiscreteClockWords
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The natural affine-system frequency parameters are the adjoints
of the represented discrete-clock elements. Their renewal shift is
an exact consequence of the group clock normal form. -/
noncomputable section
namespace PeakFlat.ClockFrequencyOrbit
open PeakFlat.DiscreteClockWords Filter Topology
open scoped RealInnerProductSpace
variable {G I V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def omega (rep : G→* (V→L[ℝ] V)) (A : G) (v : V) (clk : G→ℤ)
    (n : ℤ) (k : K clk) : V :=
  (rep (A^(-n)*k.val)).adjoint v

theorem clock_adjoint_shift (rep : G→* (V→L[ℝ] V)) (A : G) (v : V) (clk : G→ℤ)
    (hOne : clk 1=0) (hMul : ∀ x y,clk (x*y)=clk x+clk y) (hA : clk A=1)
    (g : I→G) (d : I→ℕ) (hg : ∀ i,clk (g i)=d i) (n : ℤ) (k : K clk) (i : I) :
    (rep (g i)).adjoint (omega rep A v clk n k) =
      omega rep A v clk (n-d i) (label clk hOne hMul A hA (g i) (d i) (hg i) k) := by
  unfold omega
  have H : A^(-(n-(d i:ℤ)))*(label clk hOne hMul A hA (g i) (d i) (hg i) k).val =
      (A^(-n)*k.val)*g i := by
    change A^(-(n-(d i:ℤ)))*(A^(-(d i:ℤ))*k.val*g i)=A^(-n)*k.val*g i
    group
  rw [H]
  simp only [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply]

theorem inverse_shift_norm (rep : G→* (V→L[ℝ] V)) (A : G) {r : ℝ} (hr : 0<r)
    (hR : ∀ x,‖(rep A).adjoint x‖=r*‖x‖) (v : V) :
    ‖(rep A⁻¹).adjoint v‖=r⁻¹*‖v‖ := by
  have H : (rep A).adjoint ((rep A⁻¹).adjoint v)=v := by
    calc
      _ = (rep (A⁻¹*A)).adjoint v := by rw [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp]; rfl
      _ = _ := by
        rw [inv_mul_cancel,map_one]
        change (ContinuousLinearMap.id ℝ V).adjoint v=v
        rw [ContinuousLinearMap.adjoint_id]
        rfl
  have h := hR ((rep A⁻¹).adjoint v)
  rw [H] at h
  rw [h,←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]

theorem nat_shift_norm (rep : G→* (V→L[ℝ] V)) (A : G) (r : ℝ)
    (hR : ∀ x,‖(rep A).adjoint x‖=r*‖x‖) (v : V) (n : ℕ) :
    ‖(rep (A^n)).adjoint v‖=r^n*‖v‖ := by
  induction n generalizing v with
  | zero =>
      rw [pow_zero,map_one,pow_zero,one_mul]
      change ‖(ContinuousLinearMap.id ℝ V).adjoint v‖=‖v‖
      rw [ContinuousLinearMap.adjoint_id]
      rfl
  | succ n ih =>
      rw [pow_succ,map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp]
      change ‖(rep A).adjoint ((rep (A^n)).adjoint v)‖=_
      rw [hR,ih,pow_succ']
      ring

theorem discrete_clock_radius (rep : G→* (V→L[ℝ] V)) (A : G) (v : V) (clk : G→ℤ)
    (r : ℝ) (hr : 0<r) (hA : ∀ x,‖(rep A).adjoint x‖=r*‖x‖)
    (hK : ∀ (k : K clk) x,‖(rep k.val).adjoint x‖=‖x‖) (n : ℕ) (k : K clk) :
    ‖omega rep A v clk n k‖=‖v‖*(r⁻¹)^n := by
  rw [omega,map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp]
  change ‖(rep k.val).adjoint ((rep (A^(-(n:ℤ)))).adjoint v)‖=_
  rw [hK,zpow_neg,zpow_natCast,←inv_pow,nat_shift_norm rep A⁻¹ r⁻¹ (inverse_shift_norm rep A hr hA),mul_comm]

theorem discrete_clock_decay (rep : G→* (V→L[ℝ] V)) (A : G) (v : V) (clk : G→ℤ)
    (r : ℝ) (hr : 0<r) (hr₁ : r<1) (hA : ∀ x,‖(rep A).adjoint x‖=r*‖x‖)
    (hK : ∀ (k : K clk) x,‖(rep k.val).adjoint x‖=‖x‖) (k : K clk) :
    Tendsto (omega rep A v clk · k) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hPow : Tendsto (fun n : ℕ=>r^n*‖v‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).mul_const ‖v‖
  have hN : Tendsto Int.toNat atTop atTop := by
    refine tendsto_atTop.mpr (fun m => ?_)
    filter_upwards [eventually_ge_atTop (m:ℤ)] with n hn
    omega
  refine (hPow.comp (hN.comp
    (tendsto_neg_atBot_atTop : Tendsto (fun n : ℤ=>-n) atBot atTop))).congr' ?_
  filter_upwards [eventually_le_atBot (0:ℤ)] with n hn
  have hexp : ((-n).toNat:ℤ)=-n := Int.toNat_of_nonneg (neg_nonneg.mpr hn)
  change r^(-n).toNat*‖v‖=‖omega rep A v clk n k‖
  rw [omega,map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply,hK,←hexp,zpow_natCast,nat_shift_norm rep A r hA]
  simp [max_eq_left (neg_nonneg.mpr hn)]

#print axioms clock_adjoint_shift
#print axioms discrete_clock_radius
#print axioms discrete_clock_decay
end PeakFlat.ClockFrequencyOrbit
