import EntropyIncrements.Variance.Correlation

/-!
# Variance-drop convolution factors and maximal correlation

For each index the two labels are sampled independently. They represent
the retained summand and its remainder. All comparisons between indices
are tests on the common output group. Weights may exceed one.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

universe u v
variable {G : Type v} [AddCommGroup G] [IsAddTorsionFree G]
    {J : Type*} [Fintype J] {F : J → Factor.{u} G} {j₀ : J} {w : J → ℝ}

section Bounds
variable (P : Factor.{u} G)

theorem Factor.correlation_lower (hl : 0 < P.L) :
    (exp P.L - 1) / (exp P.H - 1) ≤ P.maximalCorrelation := by
  have hy := sub_pos.mpr (one_lt_exp_iff.mpr (hl.trans_le P.entropy_order))
  rw [div_le_iff₀ hy]
  apply le_of_sq_le_sq _ (mul_nonneg (show 0 ≤ P.maximalCorrelation from Real.sqrt_nonneg _) hy.le)
  rw [mul_pow,P.maximalCorrelation_squares]
  exact P.coeff_power hl

theorem Factor.correlation_strict (hl : 0 < P.L) (ht : ¬ P.terminal) :
    (exp P.L - 1) / (exp P.H - 1) < P.maximalCorrelation := by
  have hy := sub_pos.mpr (one_lt_exp_iff.mpr (hl.trans_le P.entropy_order))
  rw [div_lt_iff₀ hy]
  by_contra! h
  have hh := pow_le_pow_left₀ (mul_nonneg
    (show 0 ≤ P.maximalCorrelation from Real.sqrt_nonneg _) hy.le) h 2
  rw [mul_pow,P.maximalCorrelation_squares] at hh
  exact (P.coeff_strict hl ht).not_ge hh

theorem Factor.correlation_eq_iff (hl : 0 < P.L) :
    (exp P.L - 1) / (exp P.H - 1) = P.maximalCorrelation ↔ P.terminal := by
  refine ⟨fun h => Classical.byContradiction fun ht => (P.correlation_strict hl ht).ne h,
    fun ht => le_antisymm (P.correlation_lower hl) ?_⟩
  rw [← P.L_eq_H.mpr ht,div_self (sub_pos.mpr (one_lt_exp_iff.mpr hl)).ne']
  exact P.maximalCorrelation_le

end Bounds

omit [IsAddTorsionFree G] in
/-- The conditional expectation is the independent average over the
remainder. It is a function of the retained value, even for repeated labels. -/
theorem criterion_of_conditional
    (hw : ∀ j, 0 ≤ w j) (hs : ∀ j, (F j).same (F j₀))
    (hv : ∀ f : G → ℝ, Bounded f →
      (∑ j, w j * (F j).law.variance ((F j).conditional f)) ≤
        (F j₀).law.variance (f ∘ (F j₀).Y)) : Criterion F j₀ w := by
  refine ⟨hw,hs,fun f hf => ?_⟩
  simp_rw [Factor.gain_eq _ hf]
  exact hv f hf

/-- Shifted entropy power, including zero-entropy outputs. -/
theorem convolution_power
    (hw : ∀ j, 0 ≤ w j) (hs : ∀ j, (F j).same (F j₀))
    (hv : ∀ f : G → ℝ, Bounded f →
      (∑ j, w j * (F j).law.variance ((F j).conditional f)) ≤
        (F j₀).law.variance (f ∘ (F j₀).Y)) :
    (∑ j, w j * (exp (F j).L - 1)^2) ≤ (exp (F j₀).H - 1)^2 :=
  (criterion_of_conditional hw hs hv).power

/-- Equality for nonconstant outputs. Inactive factors may have arbitrary remainders. -/
theorem convolution_power_eq_iff
    (hw : ∀ j, 0 ≤ w j) (hs : ∀ j, (F j).same (F j₀))
    (hv : ∀ f : G → ℝ, Bounded f →
      (∑ j, w j * (F j).law.variance ((F j).conditional f)) ≤
        (F j₀).law.variance (f ∘ (F j₀).Y)) (hh : 0 < (F j₀).H) :
    ((∑ j, w j * (exp (F j).L - 1)^2) = (exp (F j₀).H - 1)^2) ↔
      RealData.activeWeight w (fun j => (F j).L) = 1 ∧
      ∀ j, 0 < w j → 0 < (F j).L → ∀ a b, (F j).X false a = (F j).X false b :=
  (criterion_of_conditional hw hs hv).power_eq_iff hh

end EntropyIncrements.Gauss.Factors
