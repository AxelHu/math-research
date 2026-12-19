import ConditionalPowers.BothCaps
import ConditionalPowers.ScaleConstants

/-! Fixed constants in the joint band estimate, independently of
the two measures and of the dyadic scale. -/
noncomputable section
universe uPrefix
namespace ConditionalPowers.UniformScale

open MeasureTheory Metric Set GaussianPairs PowerExpansion ActualSampling TargetBand
open GaussianMajorant GaussianCap DyadicEnergy SchwartzEnvelope BothCaps ScaleConstants
open scoped ENNReal NNReal FourierTransform
variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem kernelBudget_mul (V : Type*) [AddCommGroup V] [Module ℝ V]
    (C : ℝ) (n : ℕ) (a b : ℝ≥0∞) :
    kernelBudget V C n (a*b) = kernelBudget V C n a * b := by
  unfold kernelBudget
  ac_rfl

theorem scaled_sourceBudget (V : Type*) [AddCommGroup V] [Module ℝ V]
    {M : ℝ} (hM : 0<M) (Q : ℝ) (r : ℝ≥0) (A : ℝ≥0∞) (η : ℝ) :
    sourceBudget V ((M^2)⁻¹) ((2*Q)*M) (r/⟨M,hM.le⟩)
      (A*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+η))) =
      sourceBudget V 1 (2*Q) r A * ENNReal.ofReal (M^η) := by
  unfold sourceBudget
  rw [gaussian_cutoff_scale hM,NNReal.coe_div, NNReal.coe_mk,
    gaussian_decay_scale hM,div_one,one_mul]
  let d := Module.finrank ℝ V
  have hp : 0≤strength ((M^2)⁻¹) d := by unfold strength; positivity
  calc
    _ = ENNReal.ofReal (Real.exp ((2*Q)^2)) * (ENNReal.ofReal (3^d)*A) *
        (1-ENNReal.ofReal (Real.exp (-Real.pi^2*(r:ℝ)^2))*ENNReal.ofReal (2^d))⁻¹ *
        (ENNReal.ofReal (strength ((M^2)⁻¹) d) * ENNReal.ofReal (M^(-(d:ℝ)+η))) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul hp, source_rate_power hM, ENNReal.ofReal_mul (by positivity),
        show strength 1 d = Real.pi^((d:ℝ)/2) by simp [strength]]
      ac_rfl

theorem joint_budgets_scale (V : Type*) [AddCommGroup V] [Module ℝ V]
    {M : ℝ} (hM : 0<M) (Q C : ℝ) (r : ℝ≥0) (A B : ℝ≥0∞) (n : ℕ) (α η : ℝ) :
    kernelBudget V C n (B*ENNReal.ofReal (M^(-α))) *
      sourceBudget V ((M^2)⁻¹) ((2*Q)*M) (r/⟨M,hM.le⟩)
        (A*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+η))) =
      (kernelBudget V C n B * sourceBudget V 1 (2*Q) r A) *
      ENNReal.ofReal (M^(η-α)) := by
  rw [kernelBudget_mul,scaled_sourceBudget V hM]
  calc
    _ = (kernelBudget V C n B * sourceBudget V 1 (2*Q) r A) *
      (ENNReal.ofReal (M^η) * ENNReal.ofReal (M^(-α))) := by ac_rfl
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity),combined_rate_power hM]

/-- The two coefficients are chosen from the fixed kernel and cap
constants before any scale, law, support table or amplitude is supplied. -/
theorem transverse_uniform_band_over_prefixes (g : SchwartzMap V ℂ) (Q : ℝ) (hQ : 0<Q)
    (r : ℝ≥0) (hr : 0<r)
    (hratio : Real.exp (-Real.pi^2*(r:ℝ)^2)*(2:ℝ)^Module.finrank ℝ V < 1)
    (A B : ℝ≥0∞) (hA₀ : A < ∞) (hB₀ : B < ∞) (k : ℕ) :
    ∃ D T : ℝ≥0∞, D < ∞ ∧ T < ∞ ∧ ∀ (I : Type uPrefix) [Fintype I] (M : ℝ) (_ : 0<M) (α η : ℝ)
      (ω : Measure V) [IsFiniteMeasure ω] (_ : ω univ ≤ 1)
      (p : I → ℝ) (_ : ∀ i, 0≤p i) (_ : ∑ i,p i ≤ 1)
      (f : I → ℂ) (_ : ∀ i, ‖f i‖≤1) (Z : I → V) (n : ℕ)
      (_ : ∀ v : Fin n → I, 𝓕 (g : V → ℂ) (-powerPosition Z v)=1)
      (_ : ∀ z, atomic (fun v : Fin n → I => ENNReal.ofReal (powerWeight p v))
        (powerPosition Z) (closedBall z ((r:ℝ)/M)) ≤
        A*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+η)))
      (_ : ∀ y, ω (closedBall y 1) ≤ B*ENNReal.ofReal (M^(-α)))
      (_ : ∀ᵐ x ∂ω, ‖x‖≤Q*M),
      (∫⁻ ξ, ENNReal.ofReal (‖(∑ i, (p i:ℂ)*f i*wave ξ (Z i))^n‖^2) ∂ω) ≤
        D*ENNReal.ofReal (M^(η-α)) + T*ENNReal.ofReal ((M^k)⁻¹) := by
  let N := Module.finrank ℝ V+1+k
  obtain ⟨C,hC,hDecay⟩ := schwartz_envelope g N
  let G := ENNReal.ofReal (∫ x : V, ‖g x‖)
  let D := G*(kernelBudget V C N B * sourceBudget V 1 (2*Q) r A)
  let T := G*(ENNReal.ofReal (2^N*C) *
    (ENNReal.ofReal (((2*Q)^k)⁻¹) * RapidTail.tailBase V))
  have hsr : ENNReal.ofReal (Real.exp (-Real.pi^2*(r:ℝ)^2)) *
      ENNReal.ofReal (2^Module.finrank ℝ V) < 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_lt_one]
    exact hratio
  have htr : ENNReal.ofReal (((2:ℝ)^N)⁻¹) *
      ENNReal.ofReal (2^Module.finrank ℝ V) < 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_one]
    rw [inv_mul_lt_iff₀ (by positivity),mul_one]
    exact pow_lt_pow_right₀ (by norm_num) (by dsimp [N]; omega)
  have hs : sourceBudget V 1 (2*Q) r A < ∞ := by
    unfold sourceBudget
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    apply ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA₀))
    rw [ENNReal.inv_lt_top,tsub_pos_iff_lt]
    simpa only [div_one] using hsr
  have ht : kernelBudget V C N B < ∞ := by
    unfold kernelBudget
    apply ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB₀))
    exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr htr)
  refine ⟨D,T,ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ht hs),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (RapidTail.tailBase_finite (V:=V)))),?_⟩
  intro I _ M hM α η ω _ hω1 p hp hp1 f hf Z n hg hA hB hω
  let ρ : ℝ≥0 := r/⟨M,hM.le⟩
  have hρ : 0<ρ := div_pos hr (by exact hM)
  have hE := target_power_fixed_envelope g ω hω1
    (b:=((M^2)⁻¹)) (inv_pos.mpr (by positivity))
    (r:=ρ) hρ p hp hp1 f hf Z n hg
    (A*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+η)))
    (B*ENNReal.ofReal (M^(-α))) (by simpa only [ρ,NNReal.coe_div] using hA) hB
    (Q*M) (mul_nonneg hQ.le hM.le) hω k hC hDecay
  rw [show 2*(Q*M) = (2*Q)*M by ring,
    joint_budgets_scale V hM Q C r A B N α η] at hE
  apply hE.trans
  rw [mul_add]
  refine add_le_add (le_of_eq (by dsimp [D,G]; ac_rfl)) ?_
  have hTail := ENNReal.ofReal_le_ofReal (exterior_power_rescaling hM hQ k)
  rw [ENNReal.ofReal_mul (by positivity)] at hTail
  calc
    _ = (G*(ENNReal.ofReal (2^N*C) * RapidTail.tailBase V)) *
        ENNReal.ofReal (((1+(2*Q)*M)^k)⁻¹) := by dsimp [G,N]; ac_rfl
    _ ≤ (G*(ENNReal.ofReal (2^N*C) * RapidTail.tailBase V)) *
        (ENNReal.ofReal (((2*Q)^k)⁻¹)*ENNReal.ofReal ((M^k)⁻¹)) :=
      mul_le_mul_right hTail _
    _ = _ := by dsimp [T]; ac_rfl

/-- Specialization to one fixed finite prefix alphabet. -/
theorem transverse_uniform_band (g : SchwartzMap V ℂ) (Q : ℝ) (hQ : 0<Q)
    (r : ℝ≥0) (hr : 0<r)
    (hratio : Real.exp (-Real.pi^2*(r:ℝ)^2)*(2:ℝ)^Module.finrank ℝ V < 1)
    (A B : ℝ≥0∞) (hA₀ : A < ∞) (hB₀ : B < ∞) (k : ℕ) :
    ∃ D T : ℝ≥0∞, D < ∞ ∧ T < ∞ ∧ ∀ (M : ℝ) (_ : 0<M) (α η : ℝ)
      (ω : Measure V) [IsFiniteMeasure ω] (_ : ω univ ≤ 1)
      (p : I → ℝ) (_ : ∀ i, 0≤p i) (_ : ∑ i,p i ≤ 1)
      (f : I → ℂ) (_ : ∀ i, ‖f i‖≤1) (Z : I → V) (n : ℕ)
      (_ : ∀ v : Fin n → I, 𝓕 (g : V → ℂ) (-powerPosition Z v)=1)
      (_ : ∀ z, atomic (fun v : Fin n → I => ENNReal.ofReal (powerWeight p v))
        (powerPosition Z) (closedBall z ((r:ℝ)/M)) ≤
        A*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+η)))
      (_ : ∀ y, ω (closedBall y 1) ≤ B*ENNReal.ofReal (M^(-α)))
      (_ : ∀ᵐ x ∂ω, ‖x‖≤Q*M),
      (∫⁻ ξ, ENNReal.ofReal (‖(∑ i, (p i:ℂ)*f i*wave ξ (Z i))^n‖^2) ∂ω) ≤
        D*ENNReal.ofReal (M^(η-α)) + T*ENNReal.ofReal ((M^k)⁻¹) := by
  obtain ⟨D,T,hD,hT,H⟩ := transverse_uniform_band_over_prefixes (V:=V) g Q hQ r hr hratio A B hA₀ hB₀ k
  exact ⟨D,T,hD,hT,H I⟩

/-- A fixed radius multiplier can always make the source shell
ratio strictly smaller than one. -/
theorem exists_source_shell_ratio (d : ℕ) :
    ∃ r : ℝ≥0, 0<r ∧ Real.exp (-Real.pi^2*(r:ℝ)^2)*2^d < 1 := by
  let r : ℝ≥0 := ⟨((d:ℝ)+1)/Real.pi, by positivity⟩
  have hr₀ : 0<(r:ℝ) := by dsimp [r]; positivity
  have hr : Real.pi^2*(r:ℝ)^2 = ((d:ℝ)+1)^2 := by dsimp [r]; field_simp [Real.pi_ne_zero]
  refine ⟨r,hr₀,?_⟩
  rw [neg_mul,hr]
  have hd : (d:ℝ)+1 ≤ ((d:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) d]
  have he : -((d:ℝ)+1)^2 ≤ -((d:ℝ)+1) := by linarith
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  calc
    _ ≤ Real.exp (-((d:ℝ)+1)) * (Real.exp 1)^d :=
      mul_le_mul (Real.exp_le_exp.mpr he) (pow_le_pow_left₀ (by norm_num) h2 _)
        (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-1) := by
      rw [← Real.exp_nat_mul,← Real.exp_add]
      congr 1
      ring
    _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

end ConditionalPowers.UniformScale
