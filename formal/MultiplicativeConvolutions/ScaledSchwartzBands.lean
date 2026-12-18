import MultiplicativeConvolutions.MeasureBandConvolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Exact normalization, frequency scaling, and rapid physical tails
for the actual Schwartz bands after dilation. -/
noncomputable section
namespace MultiplicativeConvolutions.ScaledSchwartzBands
open Set Filter MeasureTheory Metric
open MultiplicativeConvolutions.MeasureBandConvolution
open scoped RealInnerProductSpace FourierTransform SchwartzMap Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def scaledBand (N : ℝ) (ψ : V→ℂ) (x : V) : ℂ := ((N^Module.finrank ℝ V:ℝ):ℂ)*ψ (N•x)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem scaledBand_norm {N : ℝ} (hN : 0<N) (ψ : V→ℂ) (x : V) :
    ‖scaledBand N ψ x‖=N^Module.finrank ℝ V*‖ψ (N•x)‖ := by
  rw [scaledBand,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hN.le _)]

theorem scaledBand_integrable {N : ℝ} (hN : 0<N) (ψ : 𝓢(V,ℂ)) :
    Integrable (scaledBand N ψ) := by
  have H : Integrable (fun x=>ψ (N•x)) :=
    (integrable_comp_smul_iff volume ψ hN.ne').2 ψ.integrable
  exact H.const_mul _

theorem scaledBand_fourier {N : ℝ} (hN : 0<N) (ψ : V→ℂ) (ξ : V) :
    𝓕 (scaledBand N ψ) ξ=𝓕 ψ (N⁻¹•ξ) := by
  rw [fourier_as_phase,fourier_as_phase]
  have hφ (x : V) : negPhase ξ x=negPhase (N⁻¹•ξ) (N•x) := by
    rw [negPhase,negPhase,real_inner_smul_left,real_inner_smul_right,←mul_assoc,
      mul_inv_cancel₀ hN.ne',one_mul]
  let g (y : V) := negPhase (N⁻¹•ξ) y*ψ y
  have Hg : (∫ x,g (N•x))=((N^Module.finrank ℝ V)⁻¹:ℝ)•∫ x,g x :=
    Measure.integral_comp_smul_of_nonneg volume g N (hR:=hN.le)
  calc
    _ = ((N^Module.finrank ℝ V:ℝ):ℂ)*(∫ x,g (N•x)) := by
      calc
        _ = ∫ x,((N^Module.finrank ℝ V:ℝ):ℂ)*g (N•x) := by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [hφ,scaledBand]
          dsimp [g]
          ring
        _ = _ := integral_const_mul _ _
    _ = _ := by
      rw [Hg,Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ (pow_ne_zero _ hN.ne'),
        Complex.ofReal_one,one_mul]

theorem scaledBand_l1 {N : ℝ} (hN : 0<N) (ψ : V→ℂ) :
    (∫ x,‖scaledBand N ψ x‖)=(∫ x,‖ψ x‖) := by
  simp_rw [scaledBand_norm hN]
  have H := Measure.integral_comp_smul_of_nonneg volume (fun x=>‖ψ x‖) N (hR:=hN.le)
  rw [integral_const_mul]
  calc
    _ = N^Module.finrank ℝ V*((N^Module.finrank ℝ V)⁻¹ • ∫ x,‖ψ x‖) :=
      congrArg (fun z : ℝ=>N^Module.finrank ℝ V*z) H
    _ = _ := by rw [smul_eq_mul,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hN.ne'),one_mul]

theorem scaledBand_l1_tail {N ρ : ℝ} (hN : 0<N) (hρ : 0<ρ) (ψ : 𝓢(V,ℂ)) (k : ℕ) :
    (∫ x in (ball (0:V) ρ)ᶜ,‖scaledBand N ψ x‖)≤
      ((N*ρ)^k)⁻¹*(∫ y,‖y‖^k*‖ψ y‖) := by
  have Hset : N•(ball (0:V) ρ)ᶜ=(ball (0:V) (N*ρ))ᶜ := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem₀ hN.ne']
    simp only [mem_compl_iff,mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hN.le),
      not_lt]
    rw [←div_eq_inv_mul,le_div_iff₀ hN,mul_comm]
  have Hvol :
      (∫ x in (ball (0:V) ρ)ᶜ,‖scaledBand N ψ x‖) =
        ∫ y in (ball (0:V) (N*ρ))ᶜ,‖ψ y‖ := by
    simp_rw [scaledBand_norm hN]
    rw [integral_const_mul,Measure.setIntegral_comp_smul_of_pos volume (fun x=>‖ψ x‖) _ hN,
      Hset,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hN.ne'),one_mul]
  let P := ((N*ρ)^k)⁻¹
  have hp : 0<P := inv_pos.mpr (pow_pos (mul_pos hN hρ) _)
  rw [Hvol,←integral_const_mul]
  have hi := (ψ.integrable_pow_mul volume k).const_mul P
  refine (setIntegral_mono_on ψ.integrable.norm.integrableOn hi.integrableOn isOpen_ball.measurableSet.compl
    ?_).trans (setIntegral_le_integral hi (Eventually.of_forall (fun y=>?_)))
  · intro y hy
    have hy' : N*ρ≤‖y‖ := by
      simpa only [mem_compl_iff,mem_ball,dist_zero_right,not_lt] using hy
    have H : 1≤P*‖y‖^k := by
      dsimp [P]
      rw [←div_eq_inv_mul,le_div_iff₀ (pow_pos (mul_pos hN hρ) _),one_mul]
      exact pow_le_pow_left₀ (mul_nonneg hN.le hρ.le) hy' _
    rw [←mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg (ψ y)) H
  · exact mul_nonneg hp.le (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))

end MultiplicativeConvolutions.ScaledSchwartzBands
