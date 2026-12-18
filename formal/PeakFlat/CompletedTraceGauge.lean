import PeakFlat.PeriodicExponentialGauge
import PeakFlat.PhaseIntegerDistance
import PeakFlat.PisotTraceLattice

/-! Quantitative phase gauge from completed Pisot traces. The algebraic
classification/trace existence is an explicit input, not an axiom. -/
noncomputable section
namespace PeakFlat.CompletedTraceGauge
open Filter Topology PeakFlat.PhaseIntegerDistance

private theorem normalize_phase (x : ℝ) :
    (x:ℂ)*(2*(Real.pi:ℂ)*Complex.I)=Complex.I*((2*Real.pi*x:ℝ):ℂ) := by push_cast; ring

theorem phase_norm (x : ℝ) : ‖phase x‖=1 := by
  rw [phase,normalize_phase,Complex.norm_exp_I_mul_ofReal]

theorem phase_sub_eq (x y : ℝ) : phase (x-y) = phase x / phase y := by
  simp only [phase,Complex.ofReal_sub,sub_mul,Complex.exp_sub]

theorem phase_dist_eq (x y : ℝ) : dist (phase x) (phase y)=‖phase (x-y)-1‖ := by
  have hy : phase y ≠ 0 := by
    intro h; simpa [h] using phase_norm y
  have H : (phase (x-y)-1)*phase y=phase x-phase y := by
    rw [sub_mul, phase_sub_eq, div_mul_cancel₀ _ hy,one_mul]
  rw [dist_eq_norm,←H,norm_mul,phase_norm,mul_one]

theorem phase_close_to_one (x : ℝ) (k : ℤ) :
    ‖phase x-1‖ ≤ 2*Real.pi*|x-(k:ℝ)| := by
  rw [← phase_period_int x k,phase,normalize_phase]
  have H := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*(x-(k:ℝ)))
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    mul_assoc] using H

theorem periodic_phase_of_completed_trace (f : ℕ → ℝ) (L D : ℕ) (hL : 0<L) (hD : 0<D)
    (trace : ℕ → ℝ) (hLattice : ∀ n, ∃ k : ℤ, trace n=(k:ℝ)/(D:ℝ))
    {C q : ℝ} (hC : 0≤C) (hq : 0≤q) (hq₁ : q<1)
    (hError : ∀ᶠ n in atTop, |(f n-f (n+L))-trace n|≤C*q^n)
    (hSq : Summable (fun n : ℕ => ‖phase (f n-f (n+L))-1‖^2)) :
    ∃ (N : ℕ) (g : ℕ → ℂ), Function.Periodic g L ∧ (∀ n, ‖g n‖=1) ∧
      ∀ n, dist (phase (f (N+n))) (g n) ≤ (2*Real.pi*C)*q^n/(1-q^L) := by
  let x n := f n-f (n+L)
  have h := PeakFlat.PisotTraceLattice.eventual_integer_completed_trace x trace D hD hLattice
    hq hq₁ hError (eventually_near_integers x hSq)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hstep (n : ℕ) : dist (phase (f (N+n))) (phase (f (N+n+L))) ≤ (2*Real.pi*C)*q^n := by
    obtain ⟨k,_,hk⟩ := hN (N+n) (by omega)
    have hpow : q^(N+n)≤q^n := by
      calc
        q^(N+n)=q^N*q^n := pow_add _ _ _
        _ ≤ 1*q^n := mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq₁.le) (pow_nonneg hq n)
        _ = q^n := one_mul _
    rw [phase_dist_eq]
    exact (phase_close_to_one _ k).trans <| by
      have H := hk.trans (mul_le_mul_of_nonneg_left hpow hC)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left H (by positivity : 0≤2*Real.pi)
  obtain ⟨g,hp,he,hl⟩ := PeakFlat.PeriodicExponentialGauge.periodic_limit_of_lag_exponent
    (fun n => phase (f n)) N L hL hq hq₁ hstep
  refine ⟨N,g,hp,?_,he⟩
  intro n
  have H := (continuous_norm.tendsto (g n)).comp (hl n)
  have Hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 ‖g n‖) := by
    simpa only [Function.comp_def,phase_norm] using H
  exact tendsto_nhds_unique Hc tendsto_const_nhds

#print axioms periodic_phase_of_completed_trace
end PeakFlat.CompletedTraceGauge
