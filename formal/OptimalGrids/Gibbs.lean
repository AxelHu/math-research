import BoundedRemainder.Coding

/-! The entropy comparison and the possible benefit of a Haar component. -/

noncomputable section

namespace OptimalGrids

open Finset BoundedRemainder Real

variable {Ω ι : Type*} [DecidableEq ι] {s : Finset Ω} {w : Ω → ℝ}
    {f : Ω → ι} {K : Finset ι}

theorem partition_bound (hw : ∀ x ∈ s, 0 < w x) (hn : mass s w = 1)
    (hk : ∀ x ∈ s, f x ∈ K) (v : ι → ℝ) :
    entropy s w f + ∑ x ∈ s, w x * v (f x) ≤ log (∑ i ∈ K, exp (v i)) := by
  have hs : s.Nonempty := by
    by_contra h
    simp [mass, not_nonempty_iff_eq_empty.mp h] at hn
  obtain ⟨x,hx⟩ := hs
  have hK : K.Nonempty := ⟨f x, hk x hx⟩
  let Z := ∑ i ∈ K, exp (v i)
  have hp : 0 < Z := sum_pos (fun _ _ => exp_pos _) hK
  let z := fun i => exp (v i) * Z⁻¹
  have hz : ∀ i ∈ K, 0 < z i := fun i _ => mul_pos (exp_pos _) (inv_pos.mpr hp)
  have hsum : ∑ i ∈ K, z i = 1 := by
    unfold z
    rw [← sum_mul]
    exact mul_inv_cancel₀ hp.ne'
  have h := coding hw f K hk z hz hsum
  have he (i : ι) : -log (z i) = log Z - v i := by
    rw [show z i = exp (v i)*Z⁻¹ by rfl, log_mul (exp_pos _).ne' (inv_pos.mpr hp).ne',
      log_inv, log_exp]
    ring
  simp only [he, mul_sub, sum_sub_distrib, ← sum_mul] at h
  change entropy s w f ≤ mass s w * log Z - ∑ x ∈ s, w x * v (f x) at h
  rw [hn, one_mul] at h
  exact le_sub_iff_add_le.mp h

theorem corrected_gibbs (hw : ∀ x ∈ s, 0 < w x) (hn : mass s w = 1)
    (hk : ∀ x ∈ s, f x ∈ K) (F : ι → ℝ)
    {a t b d : ℝ} (ht : 0 ≤ t)
    (hmean : a ≤ (∑ x ∈ s, w x * F (f x)) + b*d) :
    exp (entropy s w f - t + t*a) ≤
      (∑ i ∈ K, exp (-t * (1-F i))) * exp (b*t*d) := by
  let V : ι → ℝ := fun i => -t * (1-F i)
  have h := partition_bound hw hn hk V
  have hsum : (∑ x ∈ s, w x * V (f x)) =
      -t + t * ∑ x ∈ s, w x * F (f x) := by
    calc
      _ = ∑ x ∈ s, (-t*w x + t*(w x*F (f x))) := by
        exact sum_congr rfl fun x _ => by unfold V; ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, show ∑ x ∈ s, w x = 1 from hn, mul_one]
  rw [hsum] at h
  have hp : 0 < ∑ i ∈ K, exp (V i) := by
    have hs : s.Nonempty := by
      by_contra e
      simp [mass, not_nonempty_iff_eq_empty.mp e] at hn
    obtain ⟨x,hx⟩ := hs
    exact sum_pos (fun _ _ => exp_pos _) ⟨f x, hk x hx⟩
  have hb : entropy s w f - t + t*a ≤ log (∑ i ∈ K, exp (V i)) + b*t*d := by
    linarith [mul_le_mul_of_nonneg_left hmean ht]
  have hh := exp_le_exp.mpr hb
  rw [exp_add (log _) _, exp_log hp] at hh
  exact hh

/-- The constant used to exclude an excessively large Haar component
from the finite comparisons. The input is the binary entropy bound
after using the elementary estimate on its second summand. -/
theorem haar_cap {b A : ℝ} (hb : 0 ≤ b) (ha : 0 < A)
    (h : b*log A ≤ b*(1-log b) + 2/A) : b ≤ 8/A := by
  rcases hb.eq_or_lt with he|hp
  · rw [← he]
    positivity
  rw [le_div_iff₀ ha]
  by_contra! hbad
  have h₂ : (1/2:ℝ) ≤ log 2 := by
    have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at hu
    norm_num at hu
    linarith
  have hlog := log_le_log (by norm_num : (0:ℝ) < 8) hbad.le
  rw [show (8:ℝ) = 2^3 by norm_num, log_pow, log_mul hp.ne' ha.ne'] at hlog
  norm_num at hlog
  have hl : (3/2:ℝ) ≤ log b + log A := by linarith
  have hh := mul_le_mul_of_nonneg_right h ha.le
  rw [add_mul, div_mul_cancel₀ _ ha.ne'] at hh
  linarith [mul_le_mul_of_nonneg_left hl (mul_pos hp ha).le]

end OptimalGrids
