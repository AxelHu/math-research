import Recovery.Summation

/-! # Subcritical integrability and the error at a fixed exponent -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Recovery
open FlagRecovery.Barrier Heights Slices
open scoped BoundedContinuousFunction

section Fatou

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

lemma fatou {F : ℕ → X → ℝ} {h : X → ℝ} {L : ℝ}
    (hf : ∀ n, Integrable (F n) ν) (hn : ∀ n x, 0 ≤ F n x)
    (hm : ∀ n, Measurable (F n)) (hh : Measurable h) (hp : ∀ x, 0 ≤ h x)
    (ha : ∀ᵐ x ∂ν, Tendsto (fun n ↦ F n x) atTop (𝓝 (h x)))
    (hu : ∀ n, (∫ x, F n x ∂ν) ≤ L) : Integrable h ν := by
  have ht : (∫⁻ x, ENNReal.ofReal (h x) ∂ν) ≤ ENNReal.ofReal L := by
    have he : (fun x ↦ ENNReal.ofReal (h x)) =ᶠ[ae ν]
        fun x ↦ liminf (fun n ↦ ENNReal.ofReal (F n x)) atTop := by
      filter_upwards [ha] with x hx
      exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le (fun n ↦ (hm n).ennreal_ofReal)).trans
      (liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n ↦ ?_)))
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (ae_of_all _ (hn n))]
    exact ENNReal.ofReal_le_ofReal (hu n)
  have hi := integrable_toReal_of_lintegral_ne_top hh.ennreal_ofReal.aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht)
  simpa only [ENNReal.toReal_ofReal (hp _)] using hi

end Fatou

section Integrable

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)
variable [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] {C D : ℝ}
variable (a : Fits ν μ K G C) (s : Second ν G D)
variable {τ : ℝ} (ht : 0 < τ) (hu : τ < 1)

omit [MetricSpace X] [MeasurableSpace X] in
lemma result_nn (G : ℕ → X → ℝ≥0∞) (τ : ℝ) (x : X) :
    0 ≤ result G τ x := Real.rpow_nonneg (profile_nn _ _) _

include g ht hu

theorem result_int : Integrable (result G τ) ν := by
  obtain ⟨C,a⟩ := fits g
  obtain ⟨D,s⟩ := second g
  obtain ⟨M,hM⟩ := bounded_integrals g a s ht hu
  have hh := (Real.continuous_rpow_const (sub_pos.mpr hu).le).measurable
  exact fatou (F := fun n ↦ power G τ (n+1))
    (fun n ↦ power_int g ht hu _) (fun n ↦ power_nn _ _ _)
    (fun n ↦ hh.comp (level_meas g _)) (hh.comp (profile_meas g))
    (result_nn _ _) ((power_limit g hu).mono fun _ hx ↦ hx.comp (tendsto_add_atTop_nat 1)) hM

theorem value_limit (hf : Test K f) :
    Tendsto (fun n : ℕ ↦ value ν f (power G τ (n+1))) atTop (𝓝 (value ν f (result G τ))) := by
  unfold value
  refine tendsto_integral_of_dominated_convergence (result G τ)
    (fun n ↦ (weighted (power_int g ht hu _) f).aestronglyMeasurable)
    (result_int g ht hu) (fun n ↦ ?_) ?_
  · filter_upwards [level_le g (n+1)] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hf.nonneg x) (power_nn _ _ _ _))]
    exact (hf.product_le x (power_nn _ _ _ _)).trans
      (Real.rpow_le_rpow (level_nn _ _ _) hx (sub_pos.mpr hu).le)
  filter_upwards [power_limit g hu] with x hx
  exact (hx.comp (tendsto_add_atTop_nat 1)).const_mul _

include a s in
theorem infinite_bound (hf : Test K f) :
    |value ν f (result G τ) - mean μ f * (1 / (1-exp (-τ)))| ≤
      debit C (ν.real K) + allowance τ C D (ν.real K) * (1 / (1-exp (-(τ/2)))) := by
  have hh := ((value_limit g ht hu hf).sub ((span_limit ht).const_mul (mean μ f))).abs
  have hu' := ((span_limit (half_pos ht)).const_mul (allowance τ C D (ν.real K))).const_add
    (debit C (ν.real K))
  exact le_of_tendsto_of_tendsto hh hu' (Eventually.of_forall (finite_bound g a s ht hu hf))

end Integrable

section PowerRate

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)
variable [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] {C D : ℝ}
variable (a : Fits ν μ K G C) (s : Second ν G D)
variable {τ : ℝ} (ht : 0 < τ) (hu : τ < 1)

def rate (C D V τ : ℝ) := τ * debit C V + 3 * allowance τ C D V + τ

lemma adjust {τ m : ℝ} (ht : 0 < τ) (hm : m ∈ Icc (0:ℝ) 1) :
    |τ * (m * (1 / (1-exp (-τ)))) - m| ≤ τ := by
  have hh := discount_bounds ht
  rw [show τ * (m * (1 / (1-exp (-τ)))) - m = m * (τ / (1-exp (-τ))-1) by ring,
    abs_of_nonneg (mul_nonneg hm.1 (sub_nonneg.mpr hh.1))]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hh.1) hm.2).trans (by linarith only [hh.2])

lemma twice {τ : ℝ} (ht : 0 < τ) (hu : τ < 1) :
    τ * (1 / (1-exp (-(τ/2)))) ≤ 3 := by
  have hh := (discount_bounds (half_pos ht)).2
  rw [show τ * (1 / (1-exp (-(τ/2)))) = 2*((τ/2)/(1-exp (-(τ/2)))) by ring]
  linarith only [hh,hu]

include g ht hu a s in
theorem power_error (hf : Test K f) :
    |τ * value ν f (result G τ) - mean μ f| ≤ rate C D (ν.real K) τ := by
  have hh := mul_le_mul_of_nonneg_left (infinite_bound g a s ht hu hf) ht.le
  have hmul (x : ℝ) : τ * |x| = |τ*x| := by rw [abs_mul,abs_of_pos ht]
  rw [hmul,mul_sub] at hh
  have hb := allowance_nn ht hu a.1 s.1 (show 0 ≤ ν.real K from measureReal_nonneg)
  have hl := mul_le_mul_of_nonneg_right (twice ht hu) hb
  refine (abs_sub_le _ _ _).trans ((add_le_add hh (adjust ht (mean_bounds g hf))).trans ?_)
  unfold rate
  linarith only [hl]

end PowerRate

end Recovery
end
