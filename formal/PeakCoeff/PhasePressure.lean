import PeakCoeff.TriplingIntegral
import PeakCoeff.SpectrumIntegral

/-! Strict phase separation for the actual Lebesgue pressure.
The two limits, the integrals and the strict inequality require no
dynamical or spectral hypotheses. -/

noncomputable section
namespace PeakCoeff
open Finset Filter Topology

theorem two_layer_step (t ω : ℝ) (n : ℕ) (x : ℝ) :
    triplingWeight t ω (2*n+2) x =
      triplingWeight t ω (2*n) x * twoLayer t ω (9^n*(2*Real.pi*x)) := by
  unfold triplingWeight twoLayer
  rw [show 2*n+2=2*n+1+1 by omega, sum_range_succ,sum_range_succ,
    Real.exp_add,Real.exp_add,mul_assoc]
  have hp : (3:ℝ)^(2*n) = 9^n := by norm_num [pow_mul]
  have h0 : triplingAngle ω (2*n) x = 9^n*(2*Real.pi*x)+ω := by
    unfold triplingAngle
    rw [hp]
  have h1 : triplingAngle ω (2*n+1) x = 3*(9^n*(2*Real.pi*x))+ω := by
    unfold triplingAngle
    rw [pow_succ,hp]
    ring
  rw [h0,h1]

theorem even_tripling_integral (t ω : ℝ) (n : ℕ) :
    triplingIntegral t ω (2*n) = blockIntegral t ω n := by
  have h (x : ℝ) : triplingWeight t ω (2*n) x = layers t ω n (2*Real.pi*x) := by
    unfold layers
    rw [Fin.prod_univ_eq_prod_range (fun j => twoLayer t ω (9^j*(2*Real.pi*x)))]
    induction n with
    | zero => simp [triplingWeight]
    | succ n ih => rw [mul_add,mul_one,two_layer_step,ih,prod_range_succ]
  simp only [triplingIntegral,blockIntegral,h]

theorem even_log_rate (t ω p : ℝ)
    (h : Tendsto (fun n : ℕ => Real.log (triplingIntegral t ω n) / n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => Real.log (blockIntegral t ω n) / n) atTop (𝓝 (2*p)) := by
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.mpr (fun k => ?_)
    filter_upwards [eventually_ge_atTop k] with n hn
    change k ≤ 2*n
    omega
  refine ((h.comp h2).const_mul (2:ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_def,even_tripling_integral,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

/-- At every positive tilt, the cosine pressure is strictly maximal
outside its two equivalent phases modulo 2π. -/
theorem strict_phase_separation {t ω : ℝ} (ht : 0 < t)
    (hw : ∀ b : ℤ, ω ≠ b * Real.pi) :
    ∃ p q : ℝ,
      Tendsto (fun n : ℕ => Real.log (triplingIntegral t ω n) / n) atTop (𝓝 p) ∧
      Tendsto (fun n : ℕ => Real.log (triplingIntegral t 0 n) / n) atTop (𝓝 q) ∧ p < q := by
  obtain ⟨p,hp⟩ := tripling_pressure_exists ht.le ω
  obtain ⟨q,hq⟩ := tripling_pressure_exists ht.le 0
  obtain ⟨ρ,hρ,hρ',H⟩ := block_integral_strict ht hw
  have hpos (w : ℝ) (n : ℕ) : 0 < blockIntegral t w n := by
    rw [← even_tripling_integral]
    exact tripling_integral_pos ht.le _ _
  have h := log_rate_strict (hpos ω) (hpos 0) hρ hρ' H
    (even_log_rate _ _ _ hp) (even_log_rate _ _ _ hq)
  exact ⟨p,q,hp,hq,by linarith⟩

theorem sine_pressure_lt_cosine {t : ℝ} (ht : 0 < t) :
    ∃ p q : ℝ,
      Tendsto (fun n : ℕ => Real.log (triplingIntegral t (-(Real.pi/2)) n) / n) atTop (𝓝 p) ∧
      Tendsto (fun n : ℕ => Real.log (triplingIntegral t 0 n) / n) atTop (𝓝 q) ∧ p < q := by
  apply strict_phase_separation ht
  intro b hb
  have h : ((2*b+1:ℤ):ℝ)*Real.pi = 0 := by push_cast; linarith
  exact (by omega : 2*b+1 ≠ 0) (by exact_mod_cast (mul_eq_zero.mp h).resolve_right Real.pi_ne_zero)

end PeakCoeff
