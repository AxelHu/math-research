import WeightedSpectrum.AffineScore
import WeightedSpectrum.AffineScale

/-! The supremum over all finite probability laws on distinct maps.
Its boundedness follows from the Gibbs inequality for the actual
merged reference distribution. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
open Finset

variable (S : System)

theorem word_contraction (w : Word) :
    S.ratio (highs w) (lows w) ≤ (2/3 : ℝ)^w.length := by
  induction w with
  | nil => simp [ratio]
  | cons e w ih =>
    rw [ratio_cons, List.length_cons, pow_succ']
    exact mul_le_mul (S.factor_bounds e).2.1 ih (S.ratio_pos _ _).le (by norm_num)

theorem product_contraction {n : ℕ} (hn : 0 < n) {g : Label} (hg : g ∈ S.products n) :
    0 < g.1 ∧ g.1 < 1 := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hg
  have h := S.word_contraction w
  rw [(S.level_iff.mp hw).2] at h
  exact ⟨S.ratio_pos _ _, h.trans_lt (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')⟩

variable {S} {T : Finset Label} {ν : Label → ℝ} {n : ℕ}

theorem Law.duration_pos (h : S.Law n T ν) (hn : 0 < n) :
    0 < duration T ν := by
  have ht : T.Nonempty := by
    by_contra h0
    have he := h.total
    rw [not_nonempty_iff_eq_empty.mp h0, sum_empty] at he
    exact zero_ne_one he
  refine sum_pos (fun g hg => ?_) ht
  have hh := S.product_contraction hn (h.supported hg)
  exact mul_pos (h.positive g hg) (neg_pos.mpr (Real.log_neg hh.1 hh.2))

theorem Law.divergence_nonneg (h : S.Law n T ν) {α : ℝ} (hα : 0 < α) (hβ : α < 1) :
    0 ≤ divergence T ν (S.reference α n) := by
  have hsum := sum_le_sum_of_subset_of_nonneg h.supported
    (fun g _ _ => S.reference_nonneg hα.le hβ.le n g)
  rw [S.reference_total] at hsum
  have hbase : 0 ≤ ∑ g ∈ T, (ν g - S.reference α n g) := by
    rw [sum_sub_distrib, h.total]
    exact sub_nonneg.mpr hsum
  refine hbase.trans (sum_le_sum fun g hg => ?_)
  have hu := h.positive g hg
  have hp := S.reference_pos hα hβ (h.supported hg)
  have hl := Real.log_le_sub_one_of_pos (div_pos hp hu)
  rw [Real.log_div hp.ne' hu.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl hu.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hu.ne'] at hm
  linarith only [hm]

theorem Law.score_le (h : S.Law n T ν) {α : ℝ} (hα : 0 < α) (hβ : α < 1)
    (hn : 0 < n) : score T ν (S.reference α n) ≤ 1 := by
  have hk := h.divergence_nonneg hα hβ
  have ht := h.duration_pos hn
  exact (sub_le_self _ (by positivity)).trans (min_le_left _ _)

variable (S)

def values (α : ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ (T : Finset Label) (ν : Label → ℝ), S.Law n T ν ∧ x = score T ν (S.reference α n)}

def strong (α : ℝ) (n : ℕ) : ℝ := sSup (S.values α n)

theorem values_bounded {α : ℝ} (hα : 0 < α) (hβ : α < 1) (hn : 0 < n) :
    ∀ x ∈ S.values α n, x ≤ 1 := by
  rintro _ ⟨T, ν, h, rfl⟩
  exact h.score_le hα hβ hn

theorem strong_bounds (hc : Nat.Coprime S.a S.b) (hs : S.b < S.a^2)
    (hsq : S.a = S.d^2) {α : ℝ} (hα : 0 < α) (hβ : α < 1)
    (hn : 0 < n) :
    S.lowerFloor α ≤ S.strong α n ∧ S.strong α n ≤ 1 := by
  have he : score (S.trial n) (S.trialMass n) (S.reference α n) ∈ S.values α n :=
    ⟨_, _, S.trial_law hc hs hn, rfl⟩
  have hb := S.values_bounded hα hβ hn
  exact ⟨(S.trial_score hc hs hsq hα hβ hn).trans (le_csSup ⟨1, hb⟩ he),
    csSup_le ⟨_, he⟩ hb⟩

end WeightedSpectrum.Affine.System
