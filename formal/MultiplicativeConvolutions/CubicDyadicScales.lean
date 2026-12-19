import MultiplicativeConvolutions.MarkovBandNorm
import MultiplicativeConvolutions.PolylogStateLoss
import MultiplicativeConvolutions.DyadicDensityGain
/-! At the exact paper scale N=R^3, t=2 log R, both the tail and Taylor cost are R^-1. A finite sum of the remaining strictly negative powers yields true dyadic Lp convergence. -/
noncomputable section
namespace MultiplicativeConvolutions.CubicDyadicScales
open MeasureTheory Filter Topology
open MultiplicativeConvolutions.DyadicDensityGain MultiplicativeConvolutions.MarkovBandNorm
open MultiplicativeConvolutions.ScaledSchwartzBands MultiplicativeConvolutions.DyadicSchwartzCutoff
theorem cubic_scale {R : ℝ} (hR : 0<R) : Real.exp (-(2*Real.log R))=(R^2)⁻¹ ∧
    R^3*Real.exp (-(2*Real.log R))=R ∧ R^3*Real.exp (-(2*Real.log R))^2=R⁻¹ := by
  have h : Real.exp (2*Real.log R)=R^2:=by rw [two_mul,Real.exp_add,Real.exp_log hR,pow_two]
  rw [Real.exp_neg,h]
  exact ⟨rfl,by field_simp,by field_simp⟩
theorem fine_enough (t₀ D : ℝ) {r : ℝ} (hr : 0<r) : ∀ᶠ R : ℝ in atTop,1≤R ∧ t₀≤2*Real.log R ∧ Real.exp (-(2*Real.log R))*D≤r := by
  have ht : Tendsto (fun R : ℝ=>2*Real.log R) atTop atTop:=Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  have ht' : Tendsto (fun R : ℝ=>Real.exp (-(2*Real.log R))*D) atTop (𝓝 0):=by
    simpa only [zero_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).mul_const D
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually_ge_atTop t₀,ht'.eventually_le_const hr] with R h₁ h₂ h₃;exact ⟨h₁,h₂,h₃⟩
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem cylinder_density (μ : Measure V) [IsFiniteMeasure μ] [μ.WeaklyRegular] {a b c A B C D : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hD : 0≤D)
    (h : ∀ᶠ R : ℝ in atTop, bandNorm μ (scaledBand (R^3) (baseBand V))≤A*R^(-a)+B*R^(-b)+C*R^(-c)+D*R⁻¹) :
    μ≪volume ∧ ∃ η : ℝ,0<η ∧ MemLp (fun x=>(μ.rnDeriv volume x).toReal) (ENNReal.ofReal (1+η)) volume := by
  let d:=Real.exp (Real.log 2/3)
  have hd : 1<d:=Real.one_lt_exp_iff.mpr (div_pos (Real.log_pos (by norm_num)) (by norm_num))
  have hd₀:=zero_lt_one.trans hd
  have hcube : d^3=2:=by dsimp [d];rw [←Real.exp_nat_mul];norm_num;rw [show (3:ℝ)*(Real.log 2/3)=Real.log 2 by ring,Real.exp_log (by norm_num : (0:ℝ)<2)]
  let e:=min a (min b (min c 1))
  have he : 0<e:=lt_min ha (lt_min hb (lt_min hc zero_lt_one))
  have heA : e≤a:=min_le_left _ _
  have heB : e≤b:=(min_le_right _ _).trans (min_le_left _ _)
  have heC : e≤c:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heD : e≤1:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let q:=d^(-e)
  apply actual_density_of_band_power μ (A:=A+B+C+D) (q:=q) (by positivity) (Real.rpow_nonneg hd₀.le _)
    (Real.rpow_lt_one_of_one_lt_of_neg hd (neg_neg_of_pos he))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hd).eventually h] with n hn
  have hN : (d^n)^3=(2:ℝ)^n:=by rw [←pow_mul,Nat.mul_comm,pow_mul,hcube]
  rw [hN] at hn
  have heq : (d^n)^(-e)=q^n:=by rw [←Real.rpow_natCast_mul hd₀.le,mul_comm (n:ℝ),Real.rpow_mul_natCast hd₀.le]
  have bound (v : ℝ) (hv : e≤v) : (d^n)^(-v)≤q^n:=heq ▸ Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hd.le) (neg_le_neg hv)
  have hi : (d^n)⁻¹≤q^n:=by simpa only [Real.rpow_neg_one] using bound 1 heD
  exact hn.trans ((add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (bound a heA) hA)
    (mul_le_mul_of_nonneg_left (bound b heB) hB)) (mul_le_mul_of_nonneg_left (bound c heC) hC))
    (mul_le_mul_of_nonneg_left hi hD)).trans_eq (by ring))
end MultiplicativeConvolutions.CubicDyadicScales
