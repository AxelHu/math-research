import EntropySubgroups.Window.Discount

/-!
# Exponentially small error for the left cutoff

The short-window argument charges the integral of the *upper* curve.
Both halves of a split window fit the same budget. Only at the end
do we replace that integral by a bound in terms of the original input.
-/

open EntropyIncrements Filter Real
open scoped Topology
noncomputable section

namespace EntropySubgroups.Window

variable {h L R : ℝ} {f g : Curve}

private theorem halves (hL : 0 ≤ L) (hR : L ≤ R)
    (n : ℕ) (hh : 0 ≤ h) (hw : h ≤ 2 ^ n)
    (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (hc : Covers h f g) :
    h * (1 - exp (-area L R f) - exp (-L / 4 + h / 2 + area 0 L g / 2)) ≤
      area 0 R g - area 0 R f := by
  induction n generalizing h f g with
  | zero =>
      rcases hh.eq_or_lt with hz | hp
      · rw [← hz, zero_mul]
        exact sub_nonneg.mpr (area_mono (hL.trans hR) (fun t _ => hc.dominates hh t))
      rw [pow_zero] at hw
      have he : 2 * (h / 2) = h := by ring
      have hc' : Covers (2 * (h / 2)) f g := he.symm ▸ hc
      simpa only [he] using short_window (half_pos hp) (he.trans_le hw) hL hR hf hc'
  | succ n ih =>
      have hd : 0 ≤ h / 2 := by positivity
      have hs : h / 2 ≤ 2 ^ n := by
        rw [pow_succ] at hw
        linarith only [hw]
      obtain ⟨q, hq, hleft, hqmax⟩ := enveloped hd hf
      have hright : Covers (h / 2) q g := hc.after hf (by linarith only) hqmax
      have h₁ := ih hd hs hf hleft
      have h₂ := ih hd hs hq hright
      have hlow := area_mono (u := f) (v := q) hR (fun t _ => hleft.dominates hd t)
      have hupp := area_mono (u := q) (v := g) hL (fun t _ => hright.dominates hd t)
      have hterminal := Real.exp_le_exp.mpr (neg_le_neg hlow)
      have hcost₁ : exp (-L / 4 + h / 2 / 2 + area 0 L q / 2) ≤
          exp (-L / 4 + h / 2 + area 0 L g / 2) :=
        Real.exp_le_exp.mpr (by linarith only [hh, hupp])
      have hcost₂ : exp (-L / 4 + h / 2 / 2 + area 0 L g / 2) ≤
          exp (-L / 4 + h / 2 + area 0 L g / 2) :=
        Real.exp_le_exp.mpr (by linarith only [hh])
      linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hterminal hd,
        mul_le_mul_of_nonneg_left hcost₁ hd, mul_le_mul_of_nonneg_left hcost₂ hd]

/-- The finite-window estimate using the integral of the upper curve. -/
theorem cutoff_output (hh : 0 ≤ h) (hL : 0 ≤ L) (hR : L ≤ R)
    (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (hc : Covers h f g) :
    h * (1 - exp (-area L R f) - exp (-L / 4 + h / 2 + area 0 L g / 2)) ≤
      area 0 R g - area 0 R f := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt h (by norm_num : (1:ℝ) < 2)
  exact halves hL hR n hh hn.le hf hc

/-- A finite-interval form with only input terms in the exponential.
No assumption on the value of the upper comparison at infinity is used. -/
theorem cutoff_input (hh : 0 ≤ h) (hL : 0 ≤ L) (hR : L ≤ R)
    (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (hc : Covers h f g) :
    h * (1 - exp (-area L R f) - exp (-L / 4 + h + area 0 L f / 2)) ≤
      area 0 R g - area 0 R f := by
  rcases le_total h (area 0 R g - area 0 R f) with he | he
  · apply le_trans _ he
    apply mul_le_of_le_one_right hh
    linarith only [exp_pos (-area L R f), exp_pos (-L / 4 + h + area 0 L f / 2)]
  have htail := area_mono (u := f) (v := g) hR (fun t _ => hc.dominates hh t)
  apply le_trans _ (cutoff_output hh hL hR hf hc)
  apply mul_le_mul_of_nonneg_left _ hh
  apply sub_le_sub_left
  apply Real.exp_le_exp.mpr
  linarith only [he, htail, area_split f 0 L R, area_split g 0 L R]

/-- A convenient relaxed form for assembling families of circular channels.
Both input and output are allowed to take either endpoint of the unit interval. -/
theorem cutoff (hh : 0 ≤ h) (hL : 0 ≤ L) (hR : L ≤ R)
    (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (hg : ∀ t, g t ∈ Set.Icc (0:ℝ) 1)
    (hc : Covers h f g) :
    h * (1 - exp (-area L R f) - exp (-L / 16 + 4 * (area 0 L f + h))) ≤
      area 0 R g - area 0 R f := by
  have hn := area_nonneg hL (u := f) (fun t => (hf t).1)
  have hg0 := area_nonneg hL (u := g) (fun t => (hg t).1)
  apply le_trans _ (cutoff_input hh hL hR hf hc)
  apply mul_le_mul_of_nonneg_left _ hh
  apply sub_le_sub_left
  apply Real.exp_le_exp.mpr
  linarith only [hn, hh, hL, hg0]

end EntropySubgroups.Window
