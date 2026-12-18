import ConditionalPowers.Operator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! The Fourier operator lemma uses a finite law of prefixes but
integrates over a genuine target subprobability, not only a finite net. -/
noncomputable section
namespace ConditionalPowers.MeasureOperator

open MeasureTheory Filter Finset
open scoped ENNReal

variable {I Y : Type*} [Fintype I] [MeasurableSpace Y]

private theorem integrable_kernel_sq (ν : Measure Y) [IsFiniteMeasure ν]
    (p : I → ℝ) (K : Y → I → ℂ) (hp : ∀ i, 0≤p i)
    (hm : ∀ i, Measurable (fun y=> K y i)) (hK : ∀ y i, ‖K y i‖≤1) (f : I → ℂ) :
    Integrable (fun y => ‖applyKernel p K f y‖^2) ν := by
  have hMeas : Measurable (applyKernel p K f) := by
    unfold applyKernel
    exact Finset.measurable_sum _ fun i _ => ((hm i).const_mul _).mul_const _
  apply (integrable_const ((∑ i, p i*‖f i‖)^2 : ℝ)).mono' (hMeas.norm.pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (kernel_l1 p K hp hK f y) 2

/-- The large-amplitude truncation step with the actual integrated
target law. A bound for amplitudes at most a⁻¹ transfers to all
amplitudes with input squared norm at most one. -/
theorem kernel_l2_measure (ν : Measure Y) [IsFiniteMeasure ν] (hν : ν Set.univ ≤ 1)
    (p : I → ℝ) (K : Y → I → ℂ)
    (hp : ∀ i, 0≤p i) (hm : ∀ i, Measurable (fun y=>K y i)) (hK : ∀ y i, ‖K y i‖≤1)
    {a : ℝ} (ha : 0 < a)
    (hsmall : ∀ g : I → ℂ, (∀ i, ‖g i‖ ≤ a⁻¹) →
       (∫ y, ‖applyKernel p K g y‖^2 ∂ν) ≤ a^2)
    (f : I → ℂ) (hf : ∑ i, p i*‖f i‖^2 ≤ 1) :
    (∫ y, ‖applyKernel p K f y‖^2 ∂ν) ≤ 4*a^2 := by
  let g : I → ℂ := fun i => if ‖f i‖≤a⁻¹ then f i else 0
  let h := f-g
  have hg : ∀ i, ‖g i‖ ≤ a⁻¹ := by
    intro i
    dsimp [g]
    split_ifs with hi
    · exact hi
    · simp [ha.le]
  have htail : ∑ i, p i*‖h i‖ ≤ a := by
    calc
      _ ≤ ∑ i, a*(p i*‖f i‖^2) := by
        apply sum_le_sum
        intro i _
        change p i*‖f i-g i‖ ≤ _
        dsimp [g]
        split_ifs with hh
        · rw [sub_self,norm_zero,mul_zero]
          exact mul_nonneg ha.le (mul_nonneg (hp i) (sq_nonneg _))
        · rw [sub_zero]
          have hn : 1 ≤ ‖f i‖*a := by
            apply (div_le_iff₀ ha).mp
            simpa using le_of_not_ge hh
          linarith [mul_le_mul_of_nonneg_left hn (mul_nonneg (hp i) (norm_nonneg (f i)))]
      _ ≤ a := by rw [←mul_sum]; exact mul_le_of_le_one_right ha.le hf
  have hin (g : I → ℂ) := integrable_kernel_sq ν p K hp hm hK g
  have hpoint (y : Y) : ‖applyKernel p K f y‖^2 ≤ 2*‖applyKernel p K g y‖^2 + 2*a^2 := by
    have hh := (kernel_l1 p K hp hK h y).trans htail
    have hSum := kernel_add p K g h y
    rw [show g+h=f by dsimp [h]; abel] at hSum
    rw [hSum]
    have hSumBound : ‖applyKernel p K g y‖ + ‖applyKernel p K h y‖ ≤
        ‖applyKernel p K g y‖ + a := by linarith
    have hle := (norm_add_le (applyKernel p K g y) (applyKernel p K h y)).trans hSumBound
    have hle' := pow_le_pow_left₀ (norm_nonneg _) hle 2
    exact hle'.trans (by nlinarith only [sq_nonneg (‖applyKernel p K g y‖-a)])
  have hν' : ν.real Set.univ ≤ 1 := by
    simpa only [Measure.real,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hν
  calc
    _ ≤ ∫ y, 2*‖applyKernel p K g y‖^2+2*a^2 ∂ν :=
      integral_mono (hin f) (((hin g).const_mul 2).add (integrable_const _)) hpoint
    _ = 2*(∫ y, ‖applyKernel p K g y‖^2 ∂ν)+ν.real Set.univ*(2*a^2) := by
      rw [integral_add ((hin g).const_mul 2) (integrable_const _),integral_const_mul,integral_const,smul_eq_mul]
    _ ≤ _ := by
      linarith [hsmall g hg,mul_le_mul_of_nonneg_right hν' (by positivity : 0≤2*a^2)]


/-- Jensen on a subprobability. This is the root-taking step for the
actual operator integrals when the Fourier amplitude has been raised
to the integer power of its convolution parameter. -/
theorem integral_pow_le_integral_pow_subprob (ν : Measure Y) [IsFiniteMeasure ν]
    (hν : ν Set.univ ≤ 1) (g : Y → ℝ) (hg : Integrable g ν)
    (hnneg : ∀ᵐ y ∂ν, 0 ≤ g y) {n : ℕ} (hn : 1 ≤ n)
    (hgPow : Integrable (fun y => (g y)^n) ν) :
    (∫ y, g y ∂ν)^n ≤ ∫ y, (g y)^n ∂ν := by
  by_cases h0 : ν=0
  · simp [h0,zero_pow (by omega : n ≠ 0)]
  letI : NeZero ν := ⟨h0⟩
  let m := ν.real Set.univ
  have hm : 0 < m := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr h0) (measure_ne_top _ _)
  have h1 : m ≤ 1 := by
    simpa only [m,Measure.real,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hν
  have hAve := (convexOn_pow (𝕜:=ℝ) n).map_average_le
    (continuous_id.pow n).continuousOn isClosed_Ici hnneg hg hgPow
  simp only [average_eq,smul_eq_mul,←div_eq_inv_mul] at hAve
  change ((∫ y, g y ∂ν)/m)^n ≤ (∫ y,g y^n ∂ν)/m at hAve
  rw [div_pow] at hAve
  have hMul := (div_le_div_iff₀ (pow_pos hm n) hm).mp hAve
  have hpow : m^n ≤ m := by
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ]
      exact mul_le_of_le_one_left hm.le (pow_le_one₀ hm.le h1)
  have hInt : 0 ≤ (∫ y, g y ^ n ∂ν) :=
    integral_nonneg_of_ae (hnneg.mono fun _ h => pow_nonneg h _)
  exact (mul_le_mul_iff_left₀ hm).mp (hMul.trans (mul_le_mul_of_nonneg_left hpow hInt))

/-- A high-power integrated Fourier bound gives the claimed L²
bound after taking the integer root. -/
theorem kernel_l2_of_power_bound (ν : Measure Y) [IsFiniteMeasure ν] (hν : ν Set.univ ≤ 1)
    (p : I → ℝ) (K : Y → I → ℂ) (hp : ∀ i,0≤p i)
    (hm : ∀ i, Measurable (fun y=>K y i)) (hK : ∀ y i, ‖K y i‖≤1) (f : I → ℂ)
    {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0≤R)
    (hMom : (∫ y, ‖(applyKernel p K f y)^n‖^2 ∂ν) ≤ R^n) :
    (∫ y, ‖applyKernel p K f y‖^2 ∂ν) ≤ R := by
  let g (y : Y) := ‖applyKernel p K f y‖^2
  have hMeas : Measurable (applyKernel p K f) := by
    unfold applyKernel
    exact Finset.measurable_sum _ fun i _ => ((hm i).const_mul _).mul_const _
  have hBound (y : Y) : g y ≤ (∑ i, p i*‖f i‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (kernel_l1 p K hp hK f y) 2
  have hInt : Integrable (fun y => (g y)^n) ν := by
    apply (integrable_const (((∑ i, p i*‖f i‖)^2)^n : ℝ)).mono'
      ((hMeas.norm.pow_const 2).pow_const n).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro y
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by unfold g; positivity) (hBound y) _
  have hGt : ∀ y, 0≤g y := fun _ => sq_nonneg _
  have hs := integral_pow_le_integral_pow_subprob ν hν g (integrable_kernel_sq ν p K hp hm hK f)
    (Filter.Eventually.of_forall hGt) hn hInt
  have HE : (∫ y, g y^n ∂ν) = ∫ y, ‖(applyKernel p K f y)^n‖^2 ∂ν := by
    apply integral_congr_ae
    filter_upwards with y
    simp only [g,norm_pow,←pow_mul,Nat.mul_comm 2 n]
  rw [HE] at hs
  exact (pow_le_pow_iff_left₀ (integral_nonneg hGt) hR (by omega : n ≠ 0)).mp (hs.trans hMom)

end ConditionalPowers.MeasureOperator
