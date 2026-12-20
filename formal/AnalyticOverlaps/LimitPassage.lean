import AnalyticOverlaps.LimitSum

/-! First sum all refinement gains at fixed n, then let n go to
infinity. This order allows arbitrarily late separation of products. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Real Filter
open scoped Topology

variable {e : ℕ → ℝ} {a : ℕ} {c C J M : ℝ}

lemma totalCost_tendsto (he : Tendsto e atTop (𝓝 0)) (ha : 1 ≤ a) (hc : 0 < c)
    (C J : ℝ) : Tendsto (fun n : ℕ => totalCost C J c e a n / n) atTop (𝓝 0) := by
  have hdrop : Tendsto (fun n => e (low c (scale a n 0))) atTop (𝓝 0) :=
    he.comp ((low_atTop hc).comp (scale_atTop_length ha 0))
  have h := (hdrop.const_mul (6*C*a)).add (tendsto_const_div_atTop_nhds_zero_nat (4*J))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  dsimp only [totalCost]
  have hx : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- Here Z is the conditional entropy of the long observation.
The local premises refer to the same Z at every scale. -/
theorem all_levels {h Z : ℕ → ℕ → ℝ}
    (he : Antitone e) (he0 : Tendsto e atTop (𝓝 0))
    (ha : 1 ≤ a) (hc : 0 < c) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hh : ∀ n r, 0 ≤ h n r)
    (hl : ∀ᶠ n in atTop, ∀ r, (1-relativeLoss M n) * width r * h n r ≤ Z n r)
    (hu : ∀ᶠ n in atTop, ∀ r,
      Z n r ≤ C * (budget a n r : ℝ) * drop e c (scale a n r) + J) :
    ∀ᶠ n in atTop, ∀ m, ∑ r ∈ range m, h n r ≤ totalCost C J c e a n := by
  have hloss := (relativeLoss_tendsto M).eventually_le_const (by norm_num : (0:ℝ) < 1/2)
  have hcn : ∀ᶠ n : ℕ in atTop, 1 ≤ c*n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually (eventually_ge_atTop 1)
  filter_upwards [hl, hu, hloss, hcn] with n hl' hu' hd hn
  exact sum_levels he (error_nonneg he he0) ha hc.le hn hC hJ (hh n) hd hl' hu'

/-- A limit theorem for the entire sum. No estimate on the level
where the reports become exact is required. -/
theorem refinement_tendsto {h Z : ℕ → ℕ → ℝ} {total : ℕ → ℝ}
    (he : Antitone e) (he0 : Tendsto e atTop (𝓝 0))
    (ha : 1 ≤ a) (hc : 0 < c) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hh : ∀ n r, 0 ≤ h n r)
    (hs : ∀ᶠ n in atTop, HasSum (h n) (total n))
    (hl : ∀ᶠ n in atTop, ∀ r, (1-relativeLoss M n) * width r * h n r ≤ Z n r)
    (hu : ∀ᶠ n in atTop, ∀ r,
      Z n r ≤ C * (budget a n r : ℝ) * drop e c (scale a n r) + J) :
    Tendsto (fun n : ℕ => total n / n) atTop (𝓝 0) := by
  have hcost := all_levels he he0 ha hc hC hJ hh hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (totalCost_tendsto he0 ha hc C J) ?_ ?_
  · filter_upwards [hs] with n hsn
    have hlim := (hasSum_iff_tendsto_nat_of_nonneg (hh n) (total n)).mp hsn
    exact div_nonneg (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
      (fun _ => sum_nonneg (fun r _ => hh n r))) (Nat.cast_nonneg _)
  · filter_upwards [hs, hcost] with n hsn hn
    have hlim := (hasSum_iff_tendsto_nat_of_nonneg (hh n) (total n)).mp hsn
    exact div_le_div_of_nonneg_right
      (le_of_tendsto_of_tendsto' hlim tendsto_const_nhds hn) (Nat.cast_nonneg _)

/-- The doubly exponential report may depend on all the letters, even
when different spellings represent the same product. -/
theorem rate_of_report {H initial residual : ℕ → ℝ} {hRW s : ℝ}
    (hH : Tendsto (fun n : ℕ => H n / n) atTop (𝓝 hRW))
    (hres : Tendsto (fun n : ℕ => residual n / n) atTop (𝓝 0))
    (hinit : ∀ᶠ n in atTop, initial n ≤ n*s + residual n)
    (hgain : Tendsto (fun n : ℕ => (H n - initial n) / n) atTop (𝓝 0)) :
    hRW ≤ s := by
  have hb := (hres.const_add s).add hgain
  rw [add_zero, add_zero] at hb
  apply le_of_tendsto_of_tendsto hH hb
  filter_upwards [hinit, eventually_gt_atTop 0] with n hn hn0
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn0
  field_simp
  linarith only [hn]

end AnalyticOverlaps.Limit
