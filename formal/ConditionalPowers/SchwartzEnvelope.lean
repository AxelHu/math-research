import ConditionalPowers.GaussianAtomic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! A Schwartz reproducing kernel sees only a dimension-dependent
multiple of the unit-scale mass cap of the target measure. -/
noncomputable section
namespace ConditionalPowers.SchwartzEnvelope

open MeasureTheory Metric
open DyadicEnergy GaussianAtomic
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem schwartz_envelope (g : SchwartzMap V ℂ) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ v : V, ‖g v‖ ≤ C/(1+‖v‖)^N := by
  let C : ℝ := 2^N * (Finset.Iic (N,0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g
  have h (v : V) : (1+‖v‖)^N * ‖g v‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N,0))
        (k := N) (n := 0) le_rfl le_rfl g v)
  refine ⟨C, (mul_nonneg (by positivity) (norm_nonneg _)).trans (h 0), fun v => ?_⟩
  exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using h v)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem polynomial_dyadic {C : ℝ} (hC : 0≤C) (N n : ℕ) {z : V} (hN : (2:ℝ)^n < ‖z‖) :
    C/(1+‖z‖)^N ≤ (C*(2:ℝ)^N)*(((2:ℝ)^N)⁻¹)^(n+1) := by
  let b := (2:ℝ)^N
  have hb : 0<b := by dsimp [b]; positivity
  have hden : b^n ≤ (1+‖z‖)^N := by
    dsimp [b]
    rw [← pow_mul,Nat.mul_comm N n,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) N
  have eq : (C*b)*(b⁻¹)^(n+1) = C / b^n := by
    rw [pow_succ,inv_pow,div_eq_mul_inv]
    field_simp [hb.ne']
  change _ ≤ (C*b)*(b⁻¹)^(n+1)
  rw [eq]
  exact div_le_div_of_nonneg_left hC (by positivity) hden

/-- A uniform mass cap at radius one bounds the full shifted
Schwartz-kernel integral, at every frequency center. -/
theorem targetKernel_of_envelope (g : SchwartzMap V ℂ) (ω : Measure V) (A : ℝ≥0∞)
    (hA : ∀ y, ω (closedBall y 1) ≤ A) (N : ℕ) {C : ℝ} (hC : 0≤C)
    (h : ∀ z : V, ‖g z‖ ≤ C/(1+‖z‖)^N) (y : V) : (∫⁻ x, ‖g (x-y)‖ₑ ∂ω) ≤
        ENNReal.ofReal (C*(2:ℝ)^N) * (ENNReal.ofReal (3^Module.finrank ℝ V)*A) *
        (1-ENNReal.ofReal (((2:ℝ)^N)⁻¹)*ENNReal.ofReal (2^Module.finrank ℝ V))⁻¹ := by
  apply lintegral_kernel_shell ω (fun x => ‖g (x-y)‖ₑ) y (r:=1) zero_lt_one
  · simpa only [NNReal.coe_one] using dyadic_cap ω (r:=(1:ℝ≥0)) zero_lt_one A hA y
  · intro x
    rw [← ofReal_norm_eq_enorm]
    apply ENNReal.ofReal_le_ofReal
    refine (h (x-y)).trans ((div_le_self hC ?_).trans ?_)
    · exact one_le_pow₀ (by linarith [norm_nonneg (x-y)])
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))) hC
  · intro n x hx
    rw [← ofReal_norm_eq_enorm,← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (h (x-y)).trans (polynomial_dyadic hC N n ?_)
    exact lt_of_not_ge fun hw => hx (mem_closedBall.mpr (by simpa [dist_eq_norm] using hw))

/-- A uniform mass cap at radius one bounds the full shifted
Schwartz-kernel integral, at every frequency center. -/
theorem targetKernel_unit_cap (g : SchwartzMap V ℂ) (ω : Measure V) (A : ℝ≥0∞)
    (hA : ∀ y, ω (closedBall y 1) ≤ A) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ (∀ z : V, ‖g z‖ ≤ C/(1+‖z‖)^N) ∧
      ∀ y : V, (∫⁻ x, ‖g (x-y)‖ₑ ∂ω) ≤
        ENNReal.ofReal (C*(2:ℝ)^N) * (ENNReal.ofReal (3^Module.finrank ℝ V)*A) *
        (1-ENNReal.ofReal (((2:ℝ)^N)⁻¹)*ENNReal.ofReal (2^Module.finrank ℝ V))⁻¹ := by
  obtain ⟨C,hC,h⟩ := schwartz_envelope g N
  exact ⟨C,hC,h,targetKernel_of_envelope g ω A hA N hC h⟩

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- Outside a doubled frequency-support ball, every translated
Schwartz kernel has the same explicit polynomial radial majorant.
The target need only be supported on the ball almost everywhere. -/
theorem targetKernel_exterior (g : SchwartzMap V ℂ) (ω : Measure V)
    {C R : ℝ} (hC : 0≤C) (N : ℕ) (h : ∀ z : V, ‖g z‖ ≤ C/(1+‖z‖)^N)
    (hω : ∀ᵐ x ∂ω, ‖x‖≤R) (y : V) (hy : 2*R ≤ ‖y‖) :
    (∫⁻ x, ‖g (x-y)‖ₑ ∂ω) ≤ ENNReal.ofReal (2^N*C/(1+‖y‖)^N)*ω Set.univ := by
  rw [← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [hω] with x hx
  have hT : ‖y‖ ≤ ‖x‖+‖x-y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le x (x-y)
  have hR : 1+‖y‖ ≤ 2*(1+‖x-y‖) := by linarith [norm_nonneg (x-y)]
  have hn := pow_le_pow_left₀ (by positivity) hR N
  rw [mul_pow] at hn
  rw [← ofReal_norm_eq_enorm]
  apply ENNReal.ofReal_le_ofReal
  refine (h _).trans ?_
  have hd : 0 < (1+‖x-y‖)^N := by positivity
  apply (div_le_div_iff₀ hd (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_left hn hC).trans_eq (by ring)

end ConditionalPowers.SchwartzEnvelope
