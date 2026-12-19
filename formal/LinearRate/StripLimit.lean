import LinearRate.StripStart
import LinearRate.Potential
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Exact tail, ratio and asymptotic coefficients of the strip orbit.
This gives a lower bound of d-1 at every rank d at least two. -/

noncomputable section

namespace LinearRate.Strip

open AnalyticSpectrum.Uncross MeasureTheory Filter Topology Finset

variable {d : ℕ} (h : 2 ≤ d)

include h in
theorem count_positive : 0 < (count d : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (count_bounds h).1)

include h in
theorem middle_bounds (n : ℕ) : 0 < middle d n ∧ middle d n ≤ 1/2 := by
  induction n with
  | zero =>
    have hc := count_positive h
    have hu : 2 ≤ (count d : ℝ) := by exact_mod_cast (count_bounds h).1
    rw [middle_zero]
    exact ⟨by positivity, (div_le_iff₀ hc).mpr (by linarith only [hu])⟩
  | succ n ih =>
    rw [recurrence]
    have ht : 0 < 1 - middle d n := by linarith only [ih.2]
    constructor
    · linarith only [mul_pos ih.1 ht]
    linarith only [sq_nonneg (middle d n), ih.2]

include h in
theorem middle_tendsto : Tendsto (middle d) atTop (𝓝 0) := by
  have hp := (dimension d).summable_crossing (op d) (start h) (hd d)
  have hz := (hp.tendsto_atTop_zero.div_const (count d : ℝ)).sqrt
  rw [zero_div, Real.sqrt_zero] at hz
  refine hz.congr' (Eventually.of_forall ?_)
  intro n
  rw [crossing, mul_div_cancel_left₀ _ (count_positive h).ne',
    Real.sqrt_sq (middle_bounds h n).1.le]

include h in
theorem reciprocal_step (n : ℕ) :
    (middle d (n+1))⁻¹ - (middle d n)⁻¹ = (1 - middle d n)⁻¹ := by
  have hp := (middle_bounds h n).1.ne'
  have hn : 1 - middle d n ≠ 0 := by linarith only [(middle_bounds h n).2]
  rw [recurrence, show middle d n - middle d n ^ 2 = middle d n * (1 - middle d n) by ring]
  field_simp
  ring

include h in
theorem middle_asymptotic :
    Tendsto (fun n : ℕ => (n:ℝ) * middle d n) atTop (𝓝 1) := by
  have hdiff : Tendsto (fun n : ℕ => (middle d (n+1))⁻¹ - (middle d n)⁻¹) atTop (𝓝 1) := by
    simp_rw [reciprocal_step h]
    simpa using ((middle_tendsto h).const_sub 1).inv₀ (by norm_num)
  have hinit : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (middle d 0)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (show Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)).mul_const (middle d 0)⁻¹
  have hz : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (middle d n)⁻¹) atTop (𝓝 1) := by
    have ht := hdiff.cesaro.add hinit
    simp only [sum_range_sub (fun i => (middle d i)⁻¹), mul_sub, sub_add_cancel, add_zero] at ht
    exact ht
  simpa [mul_comm] using hz.inv₀ (by norm_num)

theorem remaining_exact (n : ℕ) :
    (op d).remaining (start h) n = (count d : ℝ) * middle d n := by
  let u := fun k => (op d).remaining (start h) k - (count d : ℝ) * middle d k
  have hc (k : ℕ) : u k = u 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      apply Eq.trans _ ih
      unfold u
      rw [(op d).remaining_step (start h)
        ((dimension d).summable_crossing (op d) (start h) (hd d)) k, crossing, recurrence]
      ring
  have ht : Tendsto u atTop (𝓝 0) := by
    simpa using ((dimension d).remaining_tendsto (op d) (start h) (hd d)).sub
      ((middle_tendsto h).const_mul (count d : ℝ))
  have hconst : Tendsto (fun _ : ℕ => u 0) atTop (𝓝 (u 0)) := tendsto_const_nhds
  have hz : u 0 = 0 := tendsto_nhds_unique hconst
    (ht.congr' (Eventually.of_forall hc))
  exact sub_eq_zero.mp ((hc n).trans hz)

theorem ratio (n : ℕ) :
    (op d).remaining (start h) n ^ 2 / (op d).crossingProbability (start h) n =
      (count d : ℝ) := by
  rw [remaining_exact, crossing]
  have hc := count_positive h
  have hp := (middle_bounds h n).1
  field_simp

theorem crossing_asymptotic :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (op d).crossingProbability (start h) n)
      atTop (𝓝 (count d : ℝ)) := by
  have hg := ((middle_asymptotic h).pow 2).const_mul (count d : ℝ)
  rw [one_pow, mul_one] at hg
  apply hg.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [crossing]
  ring

theorem remaining_asymptotic :
    Tendsto (fun n : ℕ => (n:ℝ) * (op d).remaining (start h) n)
      atTop (𝓝 (count d : ℝ)) := by
  have hg := (middle_asymptotic h).const_mul (count d : ℝ)
  rw [mul_one] at hg
  apply hg.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [remaining_exact]
  ring

theorem unit_deficit (i : Fin (d/2)) :
    deficit (dimension d) (a d i) (b d i) = 1 := by
  change ((min (i.val + (i.val+1)) (i.val+1 + i.val) : ℕ) : ℝ) -
    ((min i.val (i.val+1) + min (i.val+1) i.val : ℕ) : ℝ) = 1
  rw [show min (i.val + (i.val+1)) (i.val+1 + i.val) =
    min i.val (i.val+1) + min (i.val+1) i.val + 1 by omega, Nat.cast_add, Nat.cast_one]
  ring

theorem deficit_bit (z : X d × X d) :
    deficit (dimension d) z.1 z.2 = bit (crossings (X d)) z := by
  by_cases hc : z ∈ crossings (X d)
  · rw [bit, Set.indicator_of_mem hc]
    obtain ⟨i, rfl | rfl⟩ := (cases_cross d z).mp hc
    · exact unit_deficit i
    exact (deficit_comm (dimension d) _ _).trans (unit_deficit i)
  rw [bit, Set.indicator_of_notMem hc]
  have hh : z.1 ≤ z.2 ∨ z.2 ≤ z.1 := not_not.mp hc
  unfold deficit Dimension.cut Dimension.rankR
  rcases hh with hl | hr
  · rw [inf_eq_left.mpr hl, min_eq_left ((dimension d).strict.monotone hl), sub_self]
  rw [inf_eq_right.mpr hr, min_eq_right ((dimension d).strict.monotone hr), sub_self]

theorem potential_exact (n : ℕ) :
    potential (dimension d) (law h n) = (op d).crossingProbability (start h) n := by
  rw [potential_eq (dimension d) (op d) (law h n) (hd d)]
  simp_rw [deficit_bit]
  rw [bit_mass ((dimension d).measurable_crossings (op d) (hd d))]
  rfl

theorem sharp_order :
    (dimension d).dim ⊤ = d ∧ d-1 ≤ count d ∧
      (∀ n, (op d).remaining (start h) n ^ 2 / (op d).crossingProbability (start h) n =
        (count d : ℝ)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^2 * (op d).crossingProbability (start h) n)
        atTop (𝓝 (count d : ℝ)) ∧
      Tendsto (fun n : ℕ => (n:ℝ) * (op d).remaining (start h) n)
        atTop (𝓝 (count d : ℝ)) :=
  ⟨rank_top d, (count_bounds h).2.1, ratio h, crossing_asymptotic h, remaining_asymptotic h⟩

end LinearRate.Strip
