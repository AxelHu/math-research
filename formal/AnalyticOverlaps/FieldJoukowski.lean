import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-sided observation segment

The Joukowski map sends the unit circle to the segment from 0 to b.
Every point of the disk of radius ‖b‖ has a preimage of modulus
between 1 and 8, and the surrounding annulus up to radius 16 maps
into the disk of radius 5 ‖b‖.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric

def jouk (b w : ℂ) := b * (2 + (w + w⁻¹)) / 4

def ringSet : Set ℂ := {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 16}

variable {b w z : ℂ}

lemma jouk_circle (b : ℂ) (hw : ‖w‖ = 1) :
    ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ jouk b w = b * (t : ℂ) := by
  have hre := abs_le.mp ((Complex.abs_re_le_norm w).trans_eq hw)
  refine ⟨(1 + w.re) / 2, ⟨by linarith [hre.1], by linarith [hre.2]⟩, ?_⟩
  rw [jouk, Complex.inv_eq_conj hw, Complex.add_conj]
  push_cast
  ring

lemma jouk_image (b : ℂ) (hw : w ∈ ringSet) :
    jouk b w ∈ closedBall (0 : ℂ) (5 * ‖b‖) := by
  have hinv : ‖w⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hw.1
  have hsum := (norm_add_le w w⁻¹).trans (add_le_add hw.2 hinv)
  have hp : ‖(2 : ℂ) + (w + w⁻¹)‖ ≤ 20 := by
    have ht := norm_add_le (2 : ℂ) (w + w⁻¹)
    rw [Complex.norm_two] at ht
    linarith
  rw [mem_closedBall_zero_iff, jouk, norm_div, norm_mul, Complex.norm_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hp (norm_nonneg b)]

lemma jouk_analytic (b : ℂ) : AnalyticOnNhd ℂ (jouk b) ringSet := by
  intro w hw
  have hn : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw.1)
  exact (analyticAt_const.mul (analyticAt_const.add
    (analyticAt_id.add (analyticAt_id.inv hn)))).div analyticAt_const (by norm_num)

lemma reciprocal_pair {u : ℂ} (hu : ‖u‖ ≤ 3) :
    ∃ w : ℂ, 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 8 ∧ w + w⁻¹ = 2 * u := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (u ^ 2 - 1) (show 0 < 2 by decide)
  have hb : ‖v‖ ≤ 4 := by
    have h : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 + 1 := by
      rw [← norm_pow, hv]
      apply (norm_sub_le (u ^ 2) 1).trans
      rw [norm_pow u 2, norm_one]
    nlinarith [norm_nonneg v, norm_nonneg u]
  have he : (u + v) * (u - v) = 1 := by
    rw [show (u + v) * (u - v) = u ^ 2 - v ^ 2 by ring, hv]
    ring
  by_cases h : 1 ≤ ‖u + v‖
  · refine ⟨u + v, h, (norm_add_le _ _).trans (by linarith), ?_⟩
    rw [← eq_inv_of_mul_eq_one_right he]
    ring
  · have hp : ‖u + v‖ * ‖u - v‖ = 1 := by rw [← norm_mul, he, norm_one]
    have hm : 1 ≤ ‖u - v‖ := by
      by_contra! hl
      nlinarith [norm_nonneg (u + v), norm_nonneg (u - v)]
    refine ⟨u - v, hm, (norm_sub_le _ _).trans (by linarith), ?_⟩
    rw [← eq_inv_of_mul_eq_one_left he]
    ring

lemma jouk_covers (hb : b ≠ 0) (hz : z ∈ closedBall (0 : ℂ) ‖b‖) :
    ∃ w : ℂ, w ∈ ringSet ∧ ‖w‖ ≤ 8 ∧ jouk b w = z := by
  have ht : ‖z / b‖ ≤ 1 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hb), one_mul]
    exact mem_closedBall_zero_iff.mp hz
  have hu : ‖2 * (z / b) - 1‖ ≤ 3 := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul, Complex.norm_two, norm_one]
    linarith
  obtain ⟨w, h₁, h₂, he⟩ := reciprocal_pair hu
  refine ⟨w, ⟨h₁, by linarith⟩, h₂, ?_⟩
  rw [jouk, he]
  field_simp
  ring

end AnalyticOverlaps.Field
