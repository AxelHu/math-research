import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! A first crossing on a closed set of times. The allowed backward
steps below need not be disjoint or locally finite. -/

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace TerminalDensity

/-- A crossing is possible only on the derivative-controlled part or
after a step across which no loss occurs. -/
def Backward (F : ℝ → ℝ) (C E : Set ℝ) : Prop :=
  ∀ t ∈ C, 0 < t →
    (t ∈ E ∧ ∀ z < t, ∃ u ∈ C, z < u ∧ u < t) ∨
    ∃ u ∈ C, u < t ∧ F u ≤ F t

private theorem disjoint_level {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    {a b : ℝ} (hab : a < b) {N : Set ℝ} (hN : volume N = 0) :
    ∃ r ∈ Ioo a b, r ∉ F '' N := by
  apply Set.not_subset.mp
  intro h
  have h0 := hF.hausdorffMeasure_image_le (show 0 ≤ (1 : ℝ) by norm_num) N
  rw [hausdorffMeasure_real, hN, mul_zero] at h0
  have h1 := (measure_mono h).trans h0
  rw [Real.volume_Ioo] at h1
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).not_ge h1

private theorem positive_left {F : ℝ → ℝ} {d t : ℝ}
    (hd : HasDerivAt F d t) (hdp : 0 < d) :
    ∀ᶠ u in 𝓝[<] t, F u < F t := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [hs.eventually (lt_mem_nhds hdp), self_mem_nhdsWithin] with u hu hu'
  change u < t at hu'
  change 0 < slope F t u at hu
  rw [slope_def_field] at hu
  rcases div_pos_iff.mp hu with ⟨_, hp⟩ | ⟨hn, _⟩
  · exact (hp.not_ge (sub_nonpos.mpr hu'.le)).elim
  · exact sub_neg.mp hn

theorem strict_crossing {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    {C E : Set ℝ} (hC : IsCompact C) (hn : ∀ t ∈ C, 0 ≤ t)
    (hB : Backward F C E)
    (hD : ∀ᵐ t : ℝ, t ∈ C → t ∈ E → ∃ d, HasDerivAt F d t ∧ 0 < d)
    {b : ℝ} (hb : b ∈ C) : F 0 ≤ F b := by
  by_contra! h
  obtain ⟨r, ⟨hr, hr0⟩, hrN⟩ := disjoint_level hF h (ae_iff.mp hD)
  have hc := hC.inter_right (isClosed_le hF.continuous (continuous_const (y := r)))
  obtain ⟨t, ⟨ht, htr⟩, hmin⟩ := hc.exists_isLeast ⟨b, hb, hr.le⟩
  change F t ≤ r at htr
  have ht0 : 0 < t := lt_of_le_of_ne (hn t ht) (by rintro rfl; exact hr0.not_ge htr)
  have hbefore (u : ℝ) (hu : u ∈ C) (hut : u < t) : r < F u :=
    lt_of_not_ge fun hle => hut.not_ge (hmin ⟨hu, hle⟩)
  rcases hB t ht ht0 with ⟨he, hacc⟩ | ⟨u, hu, hut, hle⟩
  · have hno : ¬∀ᶠ u in 𝓝[<] t, F u < r := by
      intro hev
      obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
      obtain ⟨u, hu, hlu, hut⟩ := hacc l hl
      exact (hbefore u hu hut).not_ge (le_of_lt (hsub ⟨hlu, hut⟩))
    have heq : F t = r := le_antisymm htr <| le_of_not_gt fun hlt =>
      hno (hF.continuous.continuousAt.continuousWithinAt.eventually (gt_mem_nhds hlt))
    have hg : t ∈ C → t ∈ E → ∃ d, HasDerivAt F d t ∧ 0 < d :=
      by_contra fun hbad => hrN ⟨t, hbad, heq⟩
    obtain ⟨d, hd, hdp⟩ := hg ht he
    exact hno (heq ▸ positive_left hd hdp)
  · exact (hbefore u hu hut).not_ge (hle.trans htr)

theorem crossing {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    {C E : Set ℝ} (hC : IsCompact C) (hn : ∀ t ∈ C, 0 ≤ t)
    (hB : Backward F C E)
    (hD : ∀ᵐ t : ℝ, t ∈ C → t ∈ E → ∃ d, HasDerivAt F d t ∧ 0 ≤ d)
    {b : ℝ} (hb : b ∈ C) : F 0 ≤ F b := by
  by_contra! h
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_mul_lt (sub_pos.mpr h) b
  let G := fun x => F x + ε * x
  have hl : LipschitzWith (K + ‖ε‖₊) G := by
    apply hF.add
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs]
  have hbG : Backward G C E := by
    intro t ht ht0
    rcases hB t ht ht0 with he | ⟨u, hu, hut, hle⟩
    · exact Or.inl he
    · exact .inr ⟨u, hu, hut, add_le_add hle (mul_le_mul_of_nonneg_left hut.le hε.le)⟩
  have hdG : ∀ᵐ t : ℝ, t ∈ C → t ∈ E → ∃ d, HasDerivAt G d t ∧ 0 < d := by
    filter_upwards [hD] with t ht
    intro htc hte
    obtain ⟨d, hd, hdp⟩ := ht htc hte
    exact ⟨d + ε * 1, hd.add ((hasDerivAt_id' t).const_mul ε), by linarith⟩
  have hle := strict_crossing hl hC hn hbG hdG hb
  dsimp [G] at hle
  linarith

end TerminalDensity
