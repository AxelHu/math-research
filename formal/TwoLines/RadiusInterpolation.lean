import TwoLines.CellSandwich
import TwoLines.LocalDimension

/-!
# From sampled radii to an unrestricted local dimension

The bracketing argument needs no uniform ratio between successive
radii. The logarithmic speed alone controls both endpoints.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology

theorem radius_bracket {R : ℕ → ℝ} (hp : ∀ n, 0 < R n) (hz : Tendsto R atTop (𝓝 0))
    {P : ℕ → Prop} (hP : ∀ᶠ n in atTop, P n) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ n, P n ∧ R (n+1) ≤ r ∧ r < R n := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hP
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (hp k)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))]
    with r hr hrk
  have h : ∃ j, k ≤ j ∧ R j ≤ r := by
    exact ((eventually_ge_atTop k).and
      (hz.eventually (ge_mem_nhds (show 0 < r from hr)))).exists
  have hs := Nat.find_spec h
  have hne : Nat.find h ≠ k := fun he => hrk.not_ge (he ▸ hs.2)
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find h ≠ 0 by omega)
  have hl : k ≤ n := by omega
  refine ⟨n, hk n hl, by rw [he] at hs; exact hs.2, ?_⟩
  exact lt_of_not_ge fun hr' => Nat.find_min h (show n < Nat.find h by omega) ⟨hl, hr'⟩

theorem shifted_index_limit (k : ℕ) :
    Tendsto (fun n : ℕ => ((n+k : ℕ):ℝ) / n) atTop (𝓝 1) := by
  simpa only [Pi.inv_apply, inv_div, inv_one, Nat.cast_add] using
    (tendsto_natCast_div_add_atTop (k:ℝ)).inv₀ one_ne_zero

theorem shifted_speed_limit {R : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hs : Tendsto (fun n : ℕ => -Real.log (R n) / n) atTop (𝓝 L))
    (b : ℝ) (j k : ℕ) :
    Tendsto (fun n : ℕ => ((n+j : ℕ):ℝ) * b / -Real.log (R (n+k)))
      atTop (𝓝 (b/L)) := by
  have hu := (shifted_index_limit j).mul_const b
  have hv := (hs.comp (tendsto_add_atTop_nat k)).mul (shifted_index_limit k)
  rw [one_mul] at hu
  rw [mul_one] at hv
  apply (hu.div hv hL.ne').congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hk : ((n+k : ℕ):ℝ) ≠ 0 := by positivity
  change ((n+j : ℕ):ℝ) / n * b / (-Real.log (R (n+k)) / ((n+k:ℕ):ℝ)
    * (((n+k:ℕ):ℝ) / n)) = _
  rw [← mul_div_assoc, div_mul_cancel₀ _ hk, div_mul_eq_mul_div, div_div_div_cancel_right₀ hn']

theorem localRatio_bounds {μ : Measure ℂ} [IsFiniteMeasure μ] {z : ℂ} {a b r m : ℝ}
    {n k : ℕ} (hm : 1 < m) (ha : 0 < a) (hb : b < 1) (har : a ≤ r) (hrb : r ≤ b)
    (hl : m⁻¹ ^ (n+1+k) ≤ μ.real (window z a))
    (hu : μ.real (window z b) ≤ m⁻¹ ^ n) :
    (n:ℝ) * Real.log m / -Real.log a ≤ localRatio μ z r ∧
    localRatio μ z r ≤ ((n+1+k:ℕ):ℝ) * Real.log m / -Real.log b := by
  have hm' := zero_lt_one.trans hm
  have hp : 0 < m⁻¹ ^ (n+1+k) := by positivity
  have h₁ := hl.trans (measureReal_mono (window_mono z har))
  have h₂ := (measureReal_mono (μ := μ) (window_mono z hrb)).trans hu
  have h₃ := Real.log_le_log hp h₁
  have h₄ := Real.log_le_log (hp.trans_le h₁) h₂
  rw [Real.log_pow, Real.log_inv, mul_neg] at h₃ h₄
  have hr := ha.trans_le har
  have h₅ : 0 < -Real.log b := neg_pos.mpr (Real.log_neg (hr.trans_le hrb) hb)
  have h₆ : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr (hrb.trans_lt hb))
  have h₇ : 0 ≤ (n:ℝ) * Real.log m :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hm).le
  rw [localRatio, ← neg_div_neg_eq (Real.log (μ.real (window z r))) (Real.log r)]
  exact ⟨div_le_div₀ (h₇.trans (le_neg.mpr h₄)) (le_neg.mpr h₄) h₆
      (neg_le_neg (Real.log_le_log ha har)),
    div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hm).le) (neg_le.mp h₃) h₅
      (neg_le_neg (Real.log_le_log hr hrb))⟩

theorem pointwise_of_sampled_mass {μ : Measure ℂ} [IsFiniteMeasure μ]
    {z : ℂ} {R : ℕ → ℝ} {m L : ℝ} {k : ℕ}
    (hm : 1 < m) (hL : 0 < L) (hp : ∀ n, 0 < R n) (hu : ∀ n, R n < 1)
    (hz : Tendsto R atTop (𝓝 0))
    (hs : Tendsto (fun n : ℕ => -Real.log (R n) / n) atTop (𝓝 L))
    (h : ∀ n, m⁻¹ ^ (n+k) ≤ μ.real (window z (R n)) ∧
      μ.real (window z (R n)) ≤ m⁻¹ ^ n) :
    Tendsto (localRatio μ z) (𝓝[>] 0) (𝓝 (Real.log m / L)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have h₁ := (shifted_speed_limit hL hs (Real.log m) 0 1).eventually (lt_mem_nhds hc)
    filter_upwards [radius_bracket hp hz h₁] with r hr
    obtain ⟨n, hn, hl, hr'⟩ := hr
    exact lt_of_lt_of_le hn (localRatio_bounds hm (hp _) (hu _) hl hr'.le
      (h (n+1)).1 (h n).2).1
  · intro c hc
    have h₁ := (shifted_speed_limit hL hs (Real.log m) (1+k) 0).eventually (gt_mem_nhds hc)
    filter_upwards [radius_bracket hp hz h₁] with r hr
    obtain ⟨n, hn, hl, hr'⟩ := hr
    rw [← Nat.add_assoc] at hn
    exact lt_of_le_of_lt (localRatio_bounds hm (hp _) (hu _) hl hr'.le
      (h (n+1)).1 (h n).2).2 hn

end
end TwoLines
