import CriticalPartners.Scales
import CriticalPartners.Mask

/-! From the sign of the analytic germ to a lower bound on every actual
conditional mean, including the finite head and the forced zero blocks. -/

noncomputable section

namespace CriticalPartners

open Finset Filter Real
open scoped Topology

theorem finite_head {f : ℕ → ℝ} (h : ∀ᶠ i in atTop, f i ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Finset ℕ, ∑ i ∈ s, f i ≤ C := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp h
  refine ⟨∑ i ∈ range a, |f i|, sum_nonneg (fun _ _ => abs_nonneg _), fun s => ?_⟩
  rw [← sum_filter_add_sum_filter_not s (fun i => i < a) f]
  have h₁ : ∑ i ∈ s with i < a, f i ≤ ∑ i ∈ range a, |f i| := by
    apply (sum_le_sum (s := s.filter (fun i => i < a)) (fun i _ => le_abs_self (f i))).trans
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ => abs_nonneg _)
  have h₂ : ∑ i ∈ s with ¬ i < a, f i ≤ 0 :=
    sum_nonpos (fun i hi => ha i (not_lt.mp (mem_filter.mp hi).2))
  linarith

theorem finite_variation {f : ℝ → ℝ} {u h : ℕ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hu : Tendsto u atTop (𝓝 0)) (hm : Antitone u) (hp : ∀ i, 0 ≤ u i)
    (he : ∀ᶠ i in atTop, h i = f (u i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j n : ℕ, j ≤ n → variation h j n ≤ C := by
  obtain ⟨K, U, hU, hK⟩ := hf.contDiffAt.exists_lipschitzOnWith
  let e (i : ℕ) := |h i - h (i + 1)| + (K : ℝ) * (u (i+1) - u i)
  have hneg : ∀ᶠ i in atTop, e i ≤ 0 := by
    obtain ⟨a, ha⟩ := eventually_atTop.mp ((hu.eventually (eventually_mem_set.mpr hU)).and he)
    filter_upwards [eventually_ge_atTop a] with i hi
    obtain ⟨hiU, hi'⟩ := ha i hi
    obtain ⟨hiU', hi''⟩ := ha (i + 1) (hi.trans (Nat.le_succ i))
    have hdist := hK.dist_le_mul _ hiU _ hiU'
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ i)))] at hdist
    unfold e
    rw [hi', hi'']
    linarith
  obtain ⟨A, hA, hsum⟩ := finite_head hneg
  refine ⟨A + K * u 0, add_nonneg hA (mul_nonneg K.coe_nonneg (hp 0)), fun j n hjn => ?_⟩
  have hh := hsum (Ico j n)
  unfold e at hh
  rw [sum_add_distrib, ← mul_sum, sum_Ico_sub u hjn] at hh
  unfold variation
  linarith only [hh, mul_le_mul_of_nonneg_left (hm (Nat.zero_le j)) K.coe_nonneg,
    mul_nonneg K.coe_nonneg (hp n)]

theorem signed_window {w h v : ℕ → ℝ} {s t : ℝ} {D : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ D)
    (hh : ∀ i, |h i| ≤ 1) (hs : |s| = 1) (hv : Antitone v)
    (hvary : ∃ C : ℝ, 0 ≤ C ∧ ∀ j n : ℕ, j ≤ n → variation h j n ≤ C)
    (hgain : ∀ᶠ i in atTop, v i / 2 ≤ s * (w i * h i - t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j n L : ℕ, j ≤ n → n ≤ 2 ^ L →
      ((n - j : ℕ) : ℝ) * v n / 2 - (D * (L : ℝ) ^ 2 + C) ≤
        s * (window w h j n - (n - j : ℕ) * t) := by
  obtain ⟨A, hA, hvar⟩ := hvary
  obtain ⟨B, hB, hcost⟩ := finite_head (f := fun i => v i / 2 - s * (w i * h i - t))
    (hgain.mono (fun _ hi => sub_nonpos.mpr hi))
  refine ⟨A + B + 2, by positivity, fun j n L hjn hL => ?_⟩
  have hraw : (∑ _i ∈ Ico j n, v n / 2) - ∑ i ∈ Ico j n, s * (w i * h i - t) ≤ B := by
    rw [← sum_sub_distrib]
    apply le_trans _ (hcost (Ico j n))
    exact sum_le_sum (fun i hi =>
      sub_le_sub (div_le_div_of_nonneg_right
        (hv (mem_Ico.mp hi).2.le) (by norm_num)) le_rfl)
  rw [← mul_sum, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Nat.card_Ico] at hraw
  have he := window_error hw hw' hh hjn hL
  have herr : |s * (window w h j n - ∑ i ∈ Ico j n, w i * h i)| ≤
      D * (L : ℝ) ^ 2 + (2 + A) := by
    rw [abs_mul, hs, one_mul]
    exact he.trans (add_le_add_right (add_le_add_right (hvar j n hjn) _) _)
  linarith only [hraw, (abs_le.mp herr).1]

end CriticalPartners
