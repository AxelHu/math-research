import EntropyIncrements.Countable.Curves

/-!
# Uniform convergence of finite Gaussian information curves

Take the supremum of the adjusted curves over all finite cuts. An explicit
bound for each cut is uniform in the time parameter. The limiting curve is
therefore independent of the exhaustion. No moment condition on the signal
or separation of its values is required.
-/

noncomputable section

open Finset Filter Topology Real

namespace EntropyIncrements.Gauss

variable {Ω : Type*}

/-- Canonical limit of the normalized finite-cut information curves. -/
def countableCurve (w Y : Ω → ℝ) (t : ℝ) : ℝ :=
  (⨆ s : Finset Ω, adjustedCurve w Y s t) - 3 / 2

private theorem curve_rescaling_error {p F D L b B : ℝ}
    (hp : 0 < p) (hD : D = p * (F + (3 / 2 - log p)))
    (hD0 : 0 ≤ D) (hDB : D ≤ B) (hDL : D ≤ L) (htail : L - D ≤ B - b) :
    |L - 3 / 2 - F| ≤ B - b + B * |1 - p⁻¹| + |log p| := by
  have he : L - 3 / 2 - F = ((L - D) + D * (1 - p⁻¹)) + (-log p) := by
    rw [hD]
    field_simp
    ring
  rw [he]
  calc
    _ ≤ |L - D| + |D * (1 - p⁻¹)| + |-log p| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hDL), abs_mul, abs_of_nonneg hD0, abs_neg]
      exact add_le_add (add_le_add htail (mul_le_mul_of_nonneg_right hDB (abs_nonneg _))) le_rfl

variable (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hw1 : HasSum w 1)
  (hent : Summable (fun i => w i * (-log (w i))))

include hw1 hent in
private theorem summable_curve_cost : Summable (fun i => w i * (3 / 2 - log (w i))) := by
  refine ((hw1.summable.mul_right (3 / 2)).add hent).congr fun i => ?_
  ring

include hw hw1 hent

/-- For any nonempty cut, the error is bounded by the omitted label costs
and the two scalar corrections caused by normalizing its mass. -/
theorem countableCurve_error {s : Finset Ω} (hs : s.Nonempty) (t : ℝ) :
    let p := ∑ i ∈ s, w i
    let B := ∑' i, w i * (3 / 2 - log (w i))
    |countableCurve w Y t - curve (cutWeight w s) (fun i => Y i.1) t| ≤
      B - (∑ i ∈ s, w i * (3 / 2 - log (w i))) + B * |1 - p⁻¹| + |log p| := by
  classical
  let B := ∑' i, w i * (3 / 2 - log (w i))
  have hm (b : Finset Ω) : (∑ i ∈ b, w i * (3 / 2 - log (w i))) ≤ B := by
    refine (summable_curve_cost w hw1 hent).sum_le_tsum b fun i _ => ?_
    have hi := le_hasSum hw1 i (fun j _ => (hw j).le)
    exact mul_nonneg (hw i).le (sub_nonneg.mpr
      ((log_nonpos (hw i).le hi).trans (by norm_num)))
  have hupper (b : Finset Ω) : adjustedCurve w Y b t ≤ B := by
    refine le_trans ?_ (hm b)
    rcases b.eq_empty_or_nonempty with rfl | hb
    · simp [adjustedCurve]
    · exact adjustedCurve_le w Y hw hb t
  have hsup : BddAbove (Set.range fun b : Finset Ω => adjustedCurve w Y b t) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact hupper b
  have hpos := adjustedCurve_pos w Y hw hw1 hs t
  refine curve_rescaling_error (sum_pos (fun i _ => hw i) hs) rfl
    hpos.le (hupper s) (le_ciSup hsup s) ?_
  rw [sub_le_iff_le_add]
  refine ciSup_le fun b => ?_
  rcases b.eq_empty_or_nonempty with rfl | hb
  · have hempty : adjustedCurve w Y ∅ t = 0 := by simp [adjustedCurve]
    rw [hempty]
    exact add_nonneg (sub_nonneg.mpr (hm s)) hpos.le
  · have hinc := adjustedCurve_sub_le w Y hw hs (subset_union_left (s₂ := b)) t
    have hmono := adjustedCurve_mono w Y hw hw1 hb (subset_union_right (s₁ := s)) t
    exact hmono.trans (sub_le_iff_le_add.mp (hinc.trans (sub_le_sub_right (hm (s ∪ b)) _)))

/-- Uniform convergence on the entire real time axis, with a limit that
does not depend on the chosen finite exhaustion. -/
theorem tendstoUniformly_countableCurve (s : ℕ → Finset Ω) (hne : ∀ n, (s n).Nonempty)
    (hmono : Monotone s) (hcover : ∀ i, ∃ n, i ∈ s n) :
    TendstoUniformly (fun n => curve (cutWeight w (s n)) (fun i => Y i.1))
      (countableCurve w Y) atTop := by
  let p := fun n => ∑ i ∈ s n, w i
  let b := fun n => ∑ i ∈ s n, w i * (3 / 2 - log (w i))
  let B := ∑' i, w i * (3 / 2 - log (w i))
  have hs := tendsto_finset_exhaustion s hmono hcover
  have hp : Tendsto p atTop (𝓝 1) :=
    (show Tendsto (fun a : Finset Ω => ∑ i ∈ a, w i) atTop (𝓝 1) from hw1).comp hs
  have hb : Tendsto b atTop (𝓝 B) :=
    (show Tendsto (fun a : Finset Ω => ∑ i ∈ a, w i * (3 / 2 - log (w i))) atTop
      (𝓝 B) from (summable_curve_cost w hw1 hent).hasSum).comp hs
  have herr : Tendsto (fun n => B - b n + B * |1 - (p n)⁻¹| + |log (p n)|)
      atTop (𝓝 0) := by
    have hinv := ((hp.inv₀ one_ne_zero).const_sub 1).abs.const_mul B
    simpa only [sub_self, inv_one, log_one, abs_zero, mul_zero, add_zero] using
      ((hb.const_sub B).add hinv).add (hp.log one_ne_zero).abs
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [herr.eventually_lt_const hε] with n hn
  intro t
  rw [Real.dist_eq]
  exact (countableCurve_error w Y hw hw1 hent (hne n) t).trans_lt hn

theorem exists_tendstoUniformly_curve (s : ℕ → Finset Ω) (hne : ∀ n, (s n).Nonempty)
    (hmono : Monotone s) (hcover : ∀ i, ∃ n, i ∈ s n) :
    ∃ F : ℝ → ℝ, TendstoUniformly
      (fun n => curve (cutWeight w (s n)) (fun i => Y i.1)) F atTop :=
  ⟨countableCurve w Y, tendstoUniformly_countableCurve w Y hw hw1 hent s hne hmono hcover⟩

end EntropyIncrements.Gauss
