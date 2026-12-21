import TwoLines.MassCover

/-!
# Hausdorff upper bound from lower mass bounds
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology Metric MassCover
open scoped ENNReal NNReal

variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {s d : ℝ}

theorem finite_hausdorff_of_lower_mass {S : Set ℂ}
    (h : ∀ z ∈ S, ∀ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal r ^ d ≤ μ (window z r))
    (hd : 0 ≤ d) :
    Measure.hausdorffMeasure d S ≤ ENNReal.ofReal 16 ^ d := by
  let R (n : ℕ) : ℝ := 1 / (n+1:ℝ)
  have hR : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : Tendsto (fun n => ENNReal.ofReal (16 * R n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hR.const_mul 16)
  choose U hc hu hp hs using fun n : ℕ =>
    MassCover.select h (show 0 < R n by unfold R; positivity)
  letI : ∀ n, Countable (U n) := fun n => (hc n).to_subtype
  have he (n : ℕ) (p : U n) : ediam (large p.val) ≤ ENNReal.ofReal (16 * R n) :=
    (large_ediam p.val).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hu n p.property).2.1 (by norm_num)))
  have hb := Measure.hausdorffMeasure_le_liminf_tsum d S
    (fun n => ENNReal.ofReal (16 * R n)) hr (fun n (p : U n) => large p.val)
    (Eventually.of_forall he) (Eventually.of_forall hs)
  apply hb.trans
  refine liminf_le_of_frequently_le ?_
  exact (Eventually.of_forall (fun n => cover_cost hd (hu n) (hp n))).frequently

theorem ExactDimensional.upper_test (h : ExactDimensional μ s) (hd : 0 ≤ d) (hs : s < d) :
    dimUpper μ ≤ ENNReal.ofReal d := by
  obtain ⟨S, hm, hf, hb⟩ := full_measurable_part (h.ae_mass_ge hd hs)
  apply (dimUpper_le hm hf).trans
  have hu := (finite_hausdorff_of_lower_mass hb hd).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.ofReal_ne_top)
  have hdim := dimH_le_of_hausdorffMeasure_ne_top (d := ⟨d, hd⟩) hu.ne
  rwa [ENNReal.coe_nnreal_eq] at hdim

end
end TwoLines
