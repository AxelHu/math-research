import CoordinateLaws.TangentScore
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Slope

/-! Below order one a single integer cap works for every fibre.
We use concavity between three integers, including zero. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real
variable {ι : Type*} [Fintype ι]

def cap (c : ι → ℕ) (k : ℕ) (i : ι) : ℕ := min (c i) k

omit [Fintype ι] in
theorem cap_le (c : ι → ℕ) (k : ℕ) (i : ι) : cap c k i ≤ c i := min_le_left _ _

theorem gain_between {q m : ℝ} (hq : q ≤ 1) {a b k : ℕ}
    (hab : a < b) (hbk : b < k) (hak : gain q m a ≤ gain q m k) :
    gain q m a ≤ gain q m b := by
  have hab' : (a : ℝ) < b := Nat.cast_lt.mpr hab
  have hbk' : (b : ℝ) < k := Nat.cast_lt.mpr hbk
  have hφ := convexOn_mul_log.slope_mono_adjacent
    (show (a : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (Nat.cast_nonneg _))
    (show (k : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (Nat.cast_nonneg _)) hab' hbk'
  rw [div_le_div_iff₀ (sub_pos.mpr hab') (sub_pos.mpr hbk')] at hφ
  have hsec :
      (gain q m a - gain q m b) * ((k : ℝ) - b) ≤
      (gain q m b - gain q m k) * ((b : ℝ) - a) := by
    unfold gain
    linarith only [mul_le_mul_of_nonneg_left hφ (sub_nonneg.mpr hq)]
  by_contra! hba
  have h₁ := mul_pos (sub_pos.mpr hba) (sub_pos.mpr hbk')
  have h₂ := mul_neg_of_neg_of_pos (sub_neg.mpr (hba.trans_le hak)) (sub_pos.mpr hab')
  exact (not_lt_of_ge hsec) (h₂.trans h₁)

theorem gain_cap {q m : ℝ} (hq : q ≤ 1) {n c k : ℕ}
    (hn : n ≤ c) (hmax : gain q m n ≤ gain q m k) :
    gain q m n ≤ gain q m (min c k) := by
  rcases le_or_gt k c with hk | hk
  · rwa [min_eq_right hk]
  rw [min_eq_left hk.le]
  rcases hn.eq_or_lt with h | h
  · rw [h]
  exact gain_between hq h hk hmax

def largest (c : ι → ℕ) := univ.sup c

theorem le_largest (c : ι → ℕ) (i : ι) : c i ≤ largest c := le_sup (mem_univ i)

theorem cap_improves {q : ℝ} (hq₀ : 0 ≤ q) (hq : q ≤ 1) {c d : ι → ℕ}
    (h : ∀ i, d i ≤ c i) (hd : 0 < mass d) :
    ∃ k : ℕ, 0 < k ∧ k ≤ largest c ∧ 0 < mass (cap c k) ∧
      score q c d ≤ score q c (cap c k) := by
  obtain ⟨k, hk, hmax⟩ := (range (largest c + 1)).exists_max_image
    (gain q (meanLog d)) ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  have hstep := improve (e := cap c k) hq₀ c hd fun i =>
    gain_cap hq (h i) (hmax (d i) (mem_range.mpr
      (Nat.lt_succ_of_le ((h i).trans (le_largest c i)))))
  refine ⟨k, Nat.pos_of_ne_zero ?_, Nat.le_of_lt_succ (mem_range.mp hk), hstep⟩
  intro hzero
  have hpos := hstep.1
  simp [hzero, mass, cap] at hpos

end CoordinateLaws.Optimal
