import TwoLines.NegativeDrift

/-!
# Pointwise averages for an ergodic probability-preserving map

This proof uses the two signs of the maximal-sum inequality with a
countable sequence of errors.
-/

namespace TwoLines.ErgodicAverage

noncomputable section

open Set MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {f : X → X} {g : X → ℝ}

theorem ae_eventually_lt_average (hf : Ergodic f μ) (hm : Measurable g)
    (hg : Integrable g μ) {c : ℝ} (hc : (∫ x, g x ∂μ) < c) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, birkhoffSum f g n x / n < c := by
  obtain ⟨b, hb, hbc⟩ := exists_between hc
  have hneg : (∫ x, (g - (fun _ : X => b)) x ∂μ) < 0 := by
    simp only [Pi.sub_apply, integral_sub hg (integrable_const b), integral_const,
      probReal_univ, one_smul, sub_neg]
    exact hb
  filter_upwards [ae_bounded_above (g := g - (fun _ : X => b)) hf (hm.sub measurable_const)
    (hg.sub (integrable_const b)) hneg] with x hx
  obtain ⟨B, hB⟩ := hx
  have hl : Tendsto (fun n : ℕ => B / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  filter_upwards [hB, hl.eventually (gt_mem_nhds (sub_pos.mpr hbc)),
    eventually_gt_atTop 0] with n hn hnb hp
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
  have h₁ := (div_lt_iff₀ hp').mp hnb
  have he : birkhoffSum f (fun _ => b) n x = (n:ℝ) * b := by
    simp [birkhoffSum]
  rw [birkhoffSum_sub, he] at hn
  exact (div_lt_iff₀ hp').mpr (by linarith)

theorem ae_eventually_close (hf : Ergodic f μ) (hm : Measurable g)
    (hg : Integrable g μ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      dist (birkhoffSum f g n x / n) (∫ y, g y ∂μ) < δ := by
  filter_upwards [ae_eventually_lt_average hf hm hg (lt_add_of_pos_right _ hδ),
    ae_eventually_lt_average (g := -g) hf hm.neg hg.neg (lt_add_of_pos_right _ hδ)] with x hu hl
  filter_upwards [hu, hl] with n hn hm'
  rw [birkhoffSum_neg, neg_div] at hm'
  have he : (∫ y, (-g) y ∂μ) = -(∫ y, g y ∂μ) := integral_neg _
  rw [he] at hm'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem ae_average_tendsto (hf : Ergodic f μ) (hm : Measurable g) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffSum f g n x / n) atTop
      (𝓝 (∫ y, g y ∂μ)) := by
  have hall := ae_all_iff.mpr fun n : ℕ =>
    ae_eventually_close hf hm hg (show 0 < 1 / (n+1:ℝ) by positivity)
  filter_upwards [hall] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (hx n).mono fun _ hk => lt_trans hk hn

end
end TwoLines.ErgodicAverage
