import AtomicProfiles.Lower

/-! The full supremum lower bound. The budget series takes values in
the extended nonnegative reals, also when the series diverges. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory SpectralThresholds Real
open scoped ENNReal

def admissible (b : ℕ) (s : ℕ → ℝ) (μ : Measure Torus) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving (times b) μ μ ∧
    μ.support.Finite ∧ ∀ r ≥ 1, bestSq μ (times b) first r ≤ s r

def outside (μ : Measure Torus) (t : ℝ) : ℝ≥0∞ :=
  ⨅ A : Finset Torus, ⨅ _ : (A.card:ℝ) ≤ exp t, μ (A : Set Torus)ᶜ

def finiteEnvelope (b : ℕ) (s : ℕ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ μ : Measure Torus, ⨆ _ : admissible b s μ, outside μ t

def budgetSeries (m : ℕ) (s : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (allowance m i * sampled m s i)

theorem envelope_lower {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m)
    (s : ℕ → ℝ) (hs : ∀ r ≥ 1, 0 ≤ s r) (ha : AntitoneOn s (Set.Ici 1)) :
    ENNReal.ofReal (1-exp (-1/8)) *
      (1 ⊓ budgetSeries m s / ENNReal.ofReal (2*wordConstant b)) ≤
      finiteEnvelope b s (m/16:ℝ) := by
  have hc : 0 ≤ 1 - exp (-1/8) := sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))
  have hd : 0 < 2 * wordConstant b := mul_pos zero_lt_two (wordConstant_pos hb)
  rw [budgetSeries, ENNReal.tsum_eq_iSup_nat, ENNReal.div_eq_inv_mul, ENNReal.mul_iSup,
    inf_iSup_eq, ENNReal.mul_iSup, finiteEnvelope]
  apply iSup_le
  intro N
  obtain ⟨μ,hp,hT,hf,hr,hl⟩ := finite_lower hb hm s hs ha N
  apply le_iSup₂_of_le μ (show admissible b s μ from ⟨hp,hT,hf,hr⟩)
  apply le_iInf
  intro A
  apply le_iInf
  intro hA
  have h := hl A hA
  have hn (i) : 0 ≤ allowance m i * sampled m s i :=
    mul_nonneg (allowance_nonneg _ _) (hs _ (index_positive hm i))
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_min, ENNReal.ofReal_one,
    ENNReal.ofReal_div_of_pos hd, ENNReal.div_eq_inv_mul, profile,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)] at h
  exact h

end AtomicProfiles
