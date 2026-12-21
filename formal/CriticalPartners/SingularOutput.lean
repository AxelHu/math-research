import CriticalPartners.Image
import CriticalPartners.Limits

/-! The negative analytic sign forces singular pushforward from the
prefix-volume estimate. All lengths, exceptions and scales are quantified. -/

noncomputable section

namespace CriticalPartners

open MeasureTheory Finset Real Filter
open scoped Topology

variable {D : ℕ} {t τ : ℝ} {q : ℝ → ℝ} {g : ℕ → ℝ}

theorem negative_costs (hg : SourceBudget g) (h : LargeWindows D t τ g q (-1)) :
    Tendsto (fun n => deviation 1 (ratio g) n - g n) atTop atTop ∧
    Tendsto (fun n => deviation 1 (ratio g) n ^ 2 / (16 * ((n : ℝ) * D))) atTop atTop := by
  suffices hh : ∀ B : ℝ, ∀ᶠ n in atTop, B ≤ deviation 1 (ratio g) n - g n ∧
      B ≤ deviation 1 (ratio g) n ^ 2 / (16 * ((n : ℝ) * D)) from
    ⟨tendsto_atTop.2 (fun B => (hh B).mono (fun _ hn => hn.1)),
      tendsto_atTop.2 (fun B => (hh B).mono (fun _ hn => hn.2))⟩
  intro B
  filter_upwards [h 1 zero_lt_one (|B| + 1), hg.cost, eventually_ge_atTop 2] with n hn hc hn'
  have h₁ := (width_cost hn' hc).1
  have h₂ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg B)
  constructor <;> linarith only [h₁, h₂, le_abs_self B, hn.1.2.2.1, hn.1.2.2.2]

theorem negative_errors (hg : SourceBudget g) (h : LargeWindows D t τ g q (-1)) (K : ℝ) :
    Tendsto (fun n => K * (2 : ℝ) ^ (g n - deviation 1 (ratio g) n)) atTop (𝓝 0) ∧
    Tendsto (fun n => exp (-(deviation 1 (ratio g) n ^ 2) / (16 * ((n : ℝ) * D))))
      atTop (𝓝 0) := by
  obtain ⟨hl, hr⟩ := negative_costs hg h
  constructor
  · have hs := (tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp hl).const_mul_atBot
      (log_pos (by norm_num : (1 : ℝ) < 2)))).const_mul K
    simpa only [Function.comp_def, mul_zero, rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      neg_sub] using hs
  · simpa only [Function.comp_def, neg_div] using
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hr))

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {f : Ω → X}

abbrev Prefix (D : ℕ) (t τ : ℝ) (g : ℕ → ℝ) (n : ℕ) :=
  BitIndices (rate D t τ (ratio g)) 0 n

def prefixBias (D : ℕ) (t τ : ℝ) (g : ℕ → ℝ) (q : ℝ → ℝ) (n : ℕ) :
    Prefix D t τ g n → ℝ :=
  array (rate D t τ (ratio g)) (probability q (ratio g)) 0 n

/-- The ambient geometry is isolated to the per-prefix cost.
Neither independence after restricting to the good event nor measurability
of its image is needed. -/
theorem singular_image (hg : SourceBudget g) (h : LargeWindows D t τ g q (-1))
    (hf : Measurable f) (read : ∀ n, Ω → Prefix D t τ g n → Bool)
    (hp : ∀ n, PrefixBound μ (read n) (prefixBias D t τ g q n))
    {K : ℝ} (hK : 0 ≤ K) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hpatch : ∀ᶠ n : ℕ in atTop, ∃ E : Set Ω, μ Eᶜ ≤ ENNReal.ofReal (b n) ∧
      ∀ x, ν (f '' {z | z ∈ E ∧ read n z = x}) ≤
        ENNReal.ofReal (K * (2 : ℝ) ^ (g n - n * t))) :
    μ.map f ⟂ₘ ν := by
  obtain ⟨h₁, h₂⟩ := negative_errors hg h K
  have hlim := (ENNReal.tendsto_ofReal h₁).add
    ((ENNReal.tendsto_ofReal hb).add (ENNReal.tendsto_ofReal h₂))
  simp only [ENNReal.ofReal_zero, add_zero] at hlim
  apply Measure.mutuallySingular_of_disjoint
  intro κ hκ hν
  suffices hzero : κ Set.univ = 0 by
    rw [Measure.measure_univ_eq_zero.mp hzero]
    exact le_rfl
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [h 1 zero_lt_one 2, hpatch] with n hn he
  obtain ⟨E, hE, hvol⟩ := he
  have hcert := (hn.2 0 (Nat.zero_le n) (by simp)).2 rfl
  rw [Nat.sub_zero] at hcert
  exact image_bound hf hκ hν (array_range _ _ _ 0 n) (hp n) hE hK hvol hcert

end CriticalPartners
