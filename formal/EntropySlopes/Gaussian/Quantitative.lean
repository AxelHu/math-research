import EntropySlopes.Gaussian.Line

/-!
# A uniform upper bound before exhaustion

We retain the shell sum from the endpoint proof. The resulting estimate
does not use the diameter of the range of the observation.
-/

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace EntropySlopes.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {d B : ℕ} {s C δ : ℝ}

private theorem integral_kernel_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → ℝ) (hm : Measurable R) (hR : ∀ x, 0 ≤ R x) (hs : 0 < s)
    (hsum : Summable fun n : ℕ => (2:ℝ)^(s*n) * μ.real {x | 2^n * R x ≤ 1}) :
    (∫⁻ x, ENNReal.ofReal (R x)^(-s) ∂μ) ≤
      μ Set.univ + ENNReal.ofReal ((2:ℝ)^s *
        (∑' n : ℕ, (2:ℝ)^(s*n) * μ.real {x | 2^n * R x ≤ 1})) := by
  have hm' (n : ℕ) : MeasurableSet {x | 2^n * R x ≤ 1} :=
    measurableSet_le (hm.const_mul _) measurable_const
  have hmeas (n : ℕ) : Measurable (shell R s n) :=
    measurable_const.indicator (hm' n)
  have hcost (n : ℕ) :
      ∫⁻ x, shell R s n x ∂μ =
        ENNReal.ofReal ((2:ℝ)^s * (2^(s*n) * μ.real {x | 2^n * R x ≤ 1})) := by
    rw [shell,lintegral_indicator_const (hm' n),← mul_assoc,
      ENNReal.ofReal_mul (show 0 ≤ (2:ℝ)^s * 2^(s*n) by positivity),
      ofReal_measureReal (measure_ne_top _ _)]
  apply le_trans (lintegral_mono (fun x => kernel_le R hs x (hR x)))
  rw [lintegral_add_left measurable_const,lintegral_const,one_mul,
    lintegral_tsum (fun i => (hmeas i).aemeasurable)]
  simp_rw [hcost]
  rw [← ENNReal.ofReal_tsum_of_nonneg _ (hsum.mul_left ((2:ℝ)^s))]
  · rw [← tsum_mul_left]
  · intro n
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) measureReal_nonneg)

def ceiling (d B : ℕ) (s C δ M : ℝ) :=
  (2:ℝ)^s * ((5:ℝ)^d * C * (1332 * M ^ 3 * (budget d (B+9000))^2 / δ))

theorem radius_bound (X : Observation Ω d) (μ : Measure Ω) [IsFiniteMeasure μ]
    {M : ℝ} (hm : μ.real Set.univ ≤ M) (ha : HasNoiseData d B)
    (hs : 0 < s) (hC : 0 < C) (hf : X.Frostman μ s C)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hg : Gap s δ) :
    (∫⁻ p, ENNReal.ofReal (X.radius p)^(-s) ∂(μ.prod μ).prod (μ.prod μ)) ≤
      ((μ.prod μ).prod (μ.prod μ)) Set.univ + ENNReal.ofReal (ceiling d B s C δ M) := by
  have he := X.endpoint μ ha hC hf hδ hd hg
  have hn := X.near_summable μ ha hC hf hδ hd hg
  refine (integral_kernel_bound _ _ X.measurable_radius (fun _ => norm_nonneg _) hs hn).trans
    (add_le_add le_rfl (ENNReal.ofReal_mono (mul_le_mul_of_nonneg_left ?_ (by positivity))))
  have hl := hn.tsum_le_tsum (X.near_normalized μ hC s)
    (he.1.mul_left ((5:ℝ)^d * C))
  rw [tsum_mul_left] at hl
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [le_div_iff₀ hδ, mul_comm]
  exact he.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg hm _) (by norm_num))
    (sq_nonneg _))

end EntropySlopes.Gaussian
