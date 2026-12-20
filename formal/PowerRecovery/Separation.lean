import PowerRecovery.Perturbation

/-! A single high-power test separates the two probability densities. -/

noncomputable section
namespace PowerRecovery

open Finset

variable {n : ℕ} {v : ℕ} {m : Fin n → ℕ} {W w : Fin n → ℝ} {z : ℝ}

theorem probe {a : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (hs : 48*a ≤ z) :
    0 ≤ response a z ∧ response a z ≤ 1/48 := by
  have hd := add_pos_of_pos_of_nonneg ha hz
  exact ⟨(div_pos ha hd).le, (div_le_iff₀ hd).mpr (by linarith)⟩

theorem probe_large {a : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (hs : 3*z ≤ a) :
    3/4 ≤ response a z :=
  (le_div_iff₀ (add_pos_of_pos_of_nonneg ha hz)).mpr (by linarith)

theorem probe_sum (hw : ∀ i, |w i| ≤ W i) (hW : ∑ i, W i ≤ 12) (hz : 0 ≤ z)
    (hs : ∀ i, 48 * param (m i) ≤ z) :
    ∑ i, w i * response (param (m i)) z ≤ 1/4 := by
  have h (i : Fin n) : w i * response (param (m i)) z ≤ W i * (1/48) := by
    obtain ⟨h1,h2⟩ := probe (param_pos (m i)) hz (hs i)
    exact mul_le_mul ((le_abs_self _).trans (hw i)) h2 h1 ((abs_nonneg _).trans (hw i))
  refine (sum_le_sum (s := univ) fun i _ => h i).trans ?_
  rw [← sum_mul]
  linarith

theorem probe_contrast (hw : ∀ i, |w i| ≤ W i) (hW : ∑ i, W i ≤ 12) (hz : 0 ≤ z)
    (hs : ∀ i, 48 * param (m i) ≤ z) (hv : 3*z ≤ param v) :
    1 / 26 ≤ (1+z) * (moment z (second v m W w) - moment z (first v m W)) := by
  have hp := scale_pos (fun i => (abs_nonneg _).trans (hw i))
  have hl : 1/13 ≤ scale W := (le_div_iff₀ (one_div_pos.mp hp)).mpr (by linarith only [hW])
  have hbig := probe_large (param_pos v) hz hv
  have hsum := probe_sum hw hW hz hs
  rw [move_moment v m W w hz]
  have hlow : 1/2 ≤ response (param v) z - ∑ i, w i * response (param (m i)) z := by
    linarith only [hsum,hbig]
  refine le_trans ?_ (mul_le_mul hl hlow (by norm_num) hp.le)
  norm_num

end PowerRecovery
