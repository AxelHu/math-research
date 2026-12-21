import EntropySlopes.RieszKernel

/-!
# Riesz energy at the exact Frostman index

This is an actual extended integral of the singular kernel against
four copies of a finite measure. The analysis on uniform lattice
signals is isolated in HasNoiseData.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace EntropySlopes

variable {Ω : Type*} [MeasurableSpace Ω] {s : ℝ}

theorem integral_kernel (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → ℝ) (hm : Measurable R) (hR : ∀ x, 0 ≤ R x) (hs : 0 < s)
    (hsum : Summable fun n : ℕ => (2:ℝ)^(s*n) * μ.real {x | 2^n * R x ≤ 1}) :
    (∫⁻ x, ENNReal.ofReal (R x)^(-s) ∂μ) < ⊤ := by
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
  apply lt_of_le_of_lt (lintegral_mono (fun x => kernel_le R hs x (hR x)))
  rw [lintegral_add_left measurable_const,lintegral_const,one_mul,
    lintegral_tsum (fun i => (hmeas i).aemeasurable)]
  apply ENNReal.add_lt_top.mpr
  refine ⟨measure_lt_top _ _,?_⟩
  simp_rw [hcost]
  rw [← ENNReal.ofReal_tsum_of_nonneg _ (hsum.mul_left ((2:ℝ)^s))]
  · exact ENNReal.ofReal_lt_top
  · intro n
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) measureReal_nonneg)

namespace Observation

variable {d B : ℕ} {C δ : ℝ}
variable (X : Observation Ω d) (μ : Measure Ω) [IsFiniteMeasure μ]

theorem measurable_val : Measurable X.val :=
  measurable_pi_lambda _ X.measurable

theorem measurable_radius : Measurable X.radius := by
  have hm : Measurable fun z : Ω × Ω => X.val z.1 + X.val z.2 :=
    (X.measurable_val.comp measurable_fst).add (X.measurable_val.comp measurable_snd)
  exact ((hm.comp measurable_fst).sub (hm.comp measurable_snd)).norm

theorem near_normalized (hC : 0 < C) (s : ℝ) (n : ℕ) :
    (2:ℝ)^(s*n) * X.nearMass μ n ≤ ((5:ℝ)^d*C) * X.additive μ s C n := by
  apply (mul_le_mul_of_nonneg_left (X.near_bound μ n)
    (show 0 ≤ (2:ℝ)^(s*n) by positivity)).trans_eq
  unfold additive scale
  field_simp

theorem near_summable (ha : HasNoiseData d B)
    (hC : 0 < C) (hf : X.Frostman μ s C) (hδ : 0 < δ) (hd : δ ≤ 1) (hg : Gap s δ) :
    Summable fun n : ℕ => (2:ℝ)^(s*n) * X.nearMass μ n := by
  have h := (X.endpoint μ ha hC hf hδ hd hg).1.mul_left ((5:ℝ)^d*C)
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) measureReal_nonneg)
    (X.near_normalized μ hC s) h

theorem riesz (ha : HasNoiseData d B) (hs : 0 < s)
    (hC : 0 < C) (hf : X.Frostman μ s C) (hδ : 0 < δ) (hd : δ ≤ 1) (hg : Gap s δ) :
    (∫⁻ p, ENNReal.ofReal (X.radius p)^(-s) ∂(μ.prod μ).prod (μ.prod μ)) < ⊤ :=
  integral_kernel _ _ X.measurable_radius (fun _ => norm_nonneg _) hs
    (X.near_summable μ ha hC hf hδ hd hg)

end Observation
end EntropySlopes
