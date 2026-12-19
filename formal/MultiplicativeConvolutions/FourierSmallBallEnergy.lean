import MultiplicativeConvolutions.RealGaussianEnergy

/-! Single-scale small-ball mass directly bounds Fourier energy on
the entire matching frequency ball (not just at sparse frequencies). -/
noncomputable section
namespace MultiplicativeConvolutions.FourierSmallBallEnergy
open Set MeasureTheory Metric Filter
open MultiplicativeConvolutions.NormSquareFourier
open MultiplicativeConvolutions.SmallBallGaussian
open MultiplicativeConvolutions.RealGaussianEnergy
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem gaussianPref_scaled {r : ℝ} (hr : 0<r) :
    gaussianPref V (Real.pi^2*r^2)=gaussianPref V (Real.pi^2)*(r⁻¹)^(Module.finrank ℝ V) := by
  unfold gaussianPref
  have hp : Real.pi/(Real.pi^2*r^2)=Real.pi/(Real.pi^2)*(r⁻¹)^2 := by
    field_simp [Real.pi_ne_zero,hr.ne']
  rw [hp,Real.mul_rpow (by positivity) (by positivity)]
  have Hn : r⁻¹^(2:ℕ)=r⁻¹^(2:ℝ) := (Real.rpow_natCast _ 2).symm
  have He : (2:ℝ)*((Module.finrank ℝ V:ℝ)/2)=(Module.finrank ℝ V:ℝ) := by ring
  rw [Hn,←Real.rpow_mul (inv_nonneg.mpr hr.le),He,Real.rpow_natCast]

theorem actual_fourier_small_ball_energy (A : ℝ) :
    ∃ C : ℝ≥0∞,C<⊤ ∧ ∀ (μ : Measure V) [IsFiniteMeasure μ] {r : ℝ},0<r→∀ {M : ℝ≥0∞},
      (∀ x,μ (ball x r)≤M)→
      (∫⁻ ξ in closedBall (0:V) (A/r),ENNReal.ofReal (‖NormSquareFourier.charFun μ ξ‖^2)) ≤
        C*(ENNReal.ofReal r⁻¹)^(Module.finrank ℝ V)*M*μ univ := by
  obtain ⟨G,hGt,hG⟩ := gaussian_ball_bound (V:=V)
  let K := Real.exp (Real.pi^2*A^2)
  have hK : 0≤K := (Real.exp_pos _).le
  let J := gaussianPref V (Real.pi^2)
  have hJ : 0≤J := by dsimp [J,gaussianPref]; positivity
  refine ⟨ENNReal.ofReal K*ENNReal.ofReal J*G,ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hGt,?_⟩
  intro μ inst r hr M hM
  let b := Real.pi^2*r^2
  let B := closedBall (0:V) (A/r)
  let E (ξ : V) := ‖NormSquareFourier.charFun μ ξ‖^2
  let f (ξ : V) := ENNReal.ofReal (gaussianWeight b ξ*E ξ)
  have hb : 0<b := by dsimp [b]; positivity
  have hJb : 0≤gaussianPref V b := by unfold gaussianPref; positivity
  have hfi : Measurable f := ENNReal.continuous_ofReal.measurable.comp
    ((continuous_gaussianWeight b).mul ((continuous_actual_charFun μ).norm.pow 2)).measurable
  have hB (ξ : V) (hξ : ξ∈B) : ENNReal.ofReal (E ξ)≤ENNReal.ofReal K*f ξ := by
    have hξ' : ‖ξ‖≤A/r := by simpa only [B,mem_closedBall,dist_zero_right] using hξ
    have hξ'' : r*‖ξ‖≤A := by
      have H := (le_div_iff₀ hr).mp hξ'
      linarith
    have hs : (r*‖ξ‖)^2≤A^2 :=
      pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg _)) hξ'' _
    have hscale : 1≤K*gaussianWeight b ξ := by
      dsimp [K,gaussianWeight,b]
      rw [←Real.exp_add,←Real.exp_zero,Real.exp_le_exp]
      nlinarith only [mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.mpr hs)]
    change ENNReal.ofReal (E ξ) ≤ ENNReal.ofReal K*ENNReal.ofReal (gaussianWeight b ξ*E ξ)
    rw [←ENNReal.ofReal_mul hK,←mul_assoc]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _) hscale)
  have hphys (p : V×V) : physicalWeight b p=Real.exp (-(dist p.2 p.1/r)^2) := by
    unfold physicalWeight b
    rw [dist_comm,dist_eq_norm]
    congr 1
    field_simp [Real.pi_ne_zero,hr.ne']
  have hphysMeas : Measurable (fun p : V×V=>ENNReal.ofReal (physicalWeight b p)) :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_physicalWeight b).measurable
  calc
    _ ≤ ∫⁻ ξ in B,ENNReal.ofReal K*f ξ :=
      setLIntegral_mono' isClosed_closedBall.measurableSet hB
    _ ≤ ∫⁻ ξ,ENNReal.ofReal K*f ξ :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal K*(∫⁻ p : V×V,ENNReal.ofReal (gaussianPref V b*physicalWeight b p) ∂(μ.prod μ)) := by
      rw [lintegral_const_mul _ hfi]
      exact congrArg (fun z=>ENNReal.ofReal K*z) (gaussian_energy_nn hb μ)
    _ = ENNReal.ofReal K*(ENNReal.ofReal (gaussianPref V b)*
          (∫⁻ x,∫⁻ y,ENNReal.ofReal (Real.exp (-(dist y x/r)^2)) ∂μ ∂μ)) := by
      simp only [ENNReal.ofReal_mul hJb]
      rw [lintegral_const_mul _ hphysMeas,lintegral_prod _ hphysMeas.aemeasurable]
      simp_rw [hphys]
    _ ≤ ENNReal.ofReal K*(ENNReal.ofReal (gaussianPref V b)*(G*M*μ univ)) := by
      gcongr
      simpa only [lintegral_const] using
        (lintegral_mono (μ:=μ) (fun (y : V)=>hG μ hr hM y))
    _ = _ := by
      rw [gaussianPref_scaled hr,ENNReal.ofReal_mul hJ,ENNReal.ofReal_pow (inv_nonneg.mpr hr.le)]
      ac_rfl

end MultiplicativeConvolutions.FourierSmallBallEnergy
