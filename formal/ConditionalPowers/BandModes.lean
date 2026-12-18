import ConditionalPowers.OperatorDecay
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod

/-! Summing the parameter Fourier modes with the actual frequency
and parameter measures. The modal coefficient estimates are
inputs, not produced by this argument. -/
noncomputable section
namespace ConditionalPowers.BandModes

open MeasureTheory Filter Set OperatorDecay
open scoped ENNReal Topology
variable {Z U I X : Type*} [Fintype I] [MeasurableSpace Z]
  [MeasurableSpace U] [MeasurableSpace X]

/-- A unit-modulus parameter Fourier mode costs nothing in the
transverse norm; its squared coefficient gain is averaged over the
actual frequency measure and retained prefix probabilities. -/
theorem integrated_mode (ν : Measure Z) (ω : Measure U)
    [SFinite ν] [SFinite ω] (p : I → ℝ) (hp : ∀ i,0≤p i) (hp1 : ∑ i,p i≤1)
    (K : Z → U → I → ℂ) (c : I → Z → ℂ) (χ : U → ℂ) (hχ : ∀ u, ‖χ u‖ = 1)
    {γ d : ℝ} (hγ : 0≤γ) (hd : 0≤d)
    (hOp : ∀ᵐ z ∂ν, ∀ f : I → ℂ,
      (∫ u, ‖applyKernel p (K z) f u‖^2 ∂ω) ≤ γ*sigma p f)
    (hc : ∀ i, Integrable (fun z=>‖c i z‖^2) ν)
    (hB : ∀ i, (∫ z, ‖c i z‖^2 ∂ν) ≤ d)
    (hI : Integrable (fun x : Z×U=>‖χ x.2 * applyKernel p (K x.1) (fun i=>c i x.1) x.2‖^2)
      (ν.prod ω)) :
    (∫ x, ‖χ x.2 * applyKernel p (K x.1) (fun i=>c i x.1) x.2‖^2 ∂ν.prod ω) ≤ γ*d := by
  have hη : ∀ x : Z×U,
      ‖χ x.2 * applyKernel p (K x.1) (fun i=>c i x.1) x.2‖^2 =
      ‖applyKernel p (K x.1) (fun i=>c i x.1) x.2‖^2 := by
    intro x
    rw [norm_mul,hχ,one_mul]
  have hIf : Integrable (fun x : Z×U => ‖applyKernel p (K x.1) (fun i=>c i x.1) x.2‖^2)
      (ν.prod ω) := hI.congr (Filter.Eventually.of_forall hη)
  let s (z : Z) := ∑ i, p i*‖c i z‖^2
  have hs : Integrable s ν := integrable_finset_sum _ (fun i _ => (hc i).const_mul _)
  have hmean : (∫ z,s z ∂ν) ≤ d := by
    unfold s
    rw [integral_finset_sum _ (fun i _ => (hc i).const_mul _)]
    simp_rw [integral_const_mul]
    calc
      _ ≤ ∑ i, p i*d := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hB i) (hp i)
      _ ≤ _ := by rw [← Finset.sum_mul]; nlinarith only [mul_le_mul_of_nonneg_right hp1 hd]
  simp_rw [hη]
  rw [integral_prod _ hIf]
  have hper := hOp.mono fun z hz => hz (fun i => c i z)
  exact (integral_mono_ae hIf.integral_prod_left (hs.const_mul γ) hper).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hmean hγ)

theorem eLpNorm_two_sq (μ : Measure X) (f : X → ℂ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
  norm_num only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num only [Nat.cast_ofNat,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),ENNReal.rpow_one]
  apply lintegral_congr
  intro x
  change (‖f x‖ₑ)^((2:ℕ):ℝ) = _
  rw [ENNReal.rpow_natCast,← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- Quantitative countable Minkowski for a pointwise convergent
series of modes. No finite approximation cardinality is paid in
the estimate. The summability and pointwise convergence obligations
are kept as separate inputs, as in the paper. -/
theorem sum_mode_norm (μ : Measure X) (f : ℕ → X → ℂ) (F : X → ℂ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ=>∑ i∈Finset.range n, f i x) atTop (𝓝 (F x)))
    (B : ℕ → ℝ≥0∞) (hB : ∀ n, eLpNorm (f n) 2 μ ≤ B n) :
    eLpNorm F 2 μ ≤ ∑' n, B n := by
  let fs (n : ℕ) : X → ℂ := ∑ i∈Finset.range n, f i
  have he (n : ℕ) (x : X) : fs n x = ∑ i∈Finset.range n, f i x := by simp [fs]
  have hlim' : ∀ᵐ x ∂μ, Tendsto (fun n=>fs n x) atTop (𝓝 (F x)) := by simpa only [he] using hlim
  refine Lp.eLpNorm_le_of_ae_tendsto (f:=fs) (Filter.Eventually.of_forall fun n : ℕ => ?_)
    (fun n => Finset.aestronglyMeasurable_sum _ (fun i _ => hf i)) hlim'
  unfold fs
  refine (eLpNorm_sum_le (fun i _ => hf i) (by norm_num)).trans ?_
  exact (Finset.sum_le_sum fun i _ => hB i).trans (ENNReal.sum_le_tsum _)

/-- The frequency/parameter product gain survives summation of the
Fourier series whenever the square-root coefficient budgets are
summable. This is the final norm summation in the local band proof. -/
theorem sum_mode_squared (μ : Measure X) (f : ℕ → X → ℂ) (F : X → ℂ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ=>∑ i∈Finset.range n, f i x) atTop (𝓝 (F x)))
    (B : ℕ → ℝ≥0∞) (hB : ∀ n, (∫⁻ x, ENNReal.ofReal (‖f n x‖^2) ∂μ) ≤ B n ^ 2) :
    (∫⁻ x, ENNReal.ofReal (‖F x‖^2) ∂μ) ≤ (∑' n, B n)^2 := by
  have h'n (n : ℕ) : eLpNorm (f n) 2 μ ≤ B n := by
    have h := hB n
    rw [← eLpNorm_two_sq] at h
    exact (ENNReal.pow_le_pow_left_iff (by norm_num : (2:ℕ)≠0)).mp h
  rw [← eLpNorm_two_sq]
  exact ENNReal.pow_le_pow_left (sum_mode_norm μ f F hf hlim B h'n)


def mode (p : I → ℝ) (K : Z → U → I → ℂ) (c : ℕ → I → Z → ℂ)
    (χ : ℕ → U → ℂ) (n : ℕ) (x : Z×U) : ℂ :=
  χ n x.2 * applyKernel p (K x.1) (fun i => c n i x.1) x.2

/-- Product-space form of the final square-summation step in the
local band proof. With γ=M^-β and coefficient L² budgets
d_n=s_n² M^(β/2), the right-hand side is a constant times M^-β/2.
Only the scalar parameter characters, common to all prefixes,
are pulled out of the transverse operator. -/
theorem integrated_series (ν : Measure Z) (ω : Measure U)
    [SFinite ν] [SFinite ω] (p : I → ℝ) (hp : ∀ i,0≤p i) (hp1 : ∑ i,p i≤1)
    (K : Z → U → I → ℂ) (c : ℕ → I → Z → ℂ) (χ : ℕ → U → ℂ)
    (hχ : ∀ n u, ‖χ n u‖=1) {γ : ℝ} (hγ : 0≤γ)
    (d : ℕ → ℝ) (hd : ∀ n, 0≤d n)
    (hOp : ∀ᵐ z ∂ν, ∀ f : I → ℂ,
      (∫ u, ‖applyKernel p (K z) f u‖^2 ∂ω) ≤ γ*sigma p f)
    (hc : ∀ n i, Integrable (fun z=>‖c n i z‖^2) ν)
    (hB : ∀ n i, (∫ z, ‖c n i z‖^2 ∂ν) ≤ d n)
    (hI : ∀ n, Integrable (fun x => ‖mode p K c χ n x‖^2) (ν.prod ω))
    (hm : ∀ n, AEStronglyMeasurable (mode p K c χ n) (ν.prod ω))
    (F : Z×U → ℂ)
    (hlim : ∀ᵐ x ∂ν.prod ω,
      Tendsto (fun N : ℕ=>∑ n∈Finset.range N, mode p K c χ n x) atTop (𝓝 (F x))) :
    (∫⁻ x, ENNReal.ofReal (‖F x‖^2) ∂ν.prod ω) ≤
      ENNReal.ofReal γ * (∑' n, ENNReal.ofReal (Real.sqrt (d n)))^2 := by
  let B (n : ℕ) := ENNReal.ofReal (Real.sqrt γ)*ENNReal.ofReal (Real.sqrt (d n))
  have hBn (n : ℕ) : B n^2 = ENNReal.ofReal (γ*d n) := by
    dsimp [B]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg γ),← ENNReal.ofReal_pow (by positivity),
      mul_pow,Real.sq_sqrt hγ,Real.sq_sqrt (hd n)]
  have hE (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (‖mode p K c χ n x‖^2) ∂ν.prod ω) ≤ B n ^ 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hI n) (Filter.Eventually.of_forall fun _ => sq_nonneg _),hBn]
    apply ENNReal.ofReal_le_ofReal
    exact integrated_mode ν ω p hp hp1 K (c n) (χ n) (hχ n) hγ (hd n) hOp (hc n) (hB n) (hI n)
  have H := sum_mode_squared (ν.prod ω) _ F hm hlim B hE
  refine H.trans_eq ?_
  dsimp [B]
  rw [ENNReal.tsum_mul_left,mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg γ),Real.sq_sqrt hγ]

end ConditionalPowers.BandModes
