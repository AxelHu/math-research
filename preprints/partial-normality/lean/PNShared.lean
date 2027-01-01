import PNWave

/-! # A single contraction function for a family of digit laws -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

def major (a t : ℝ) : ℝ := 1 - 2*a + a*‖1 + wave t‖

theorem major_cont (a : ℝ) : Continuous (major a) :=
  continuous_const.add (continuous_const.mul (continuous_const.add wave_cont).norm)

theorem major_nn {a : ℝ} (ha : 0 < a) (ha' : 2*a ≤ 1) (t : ℝ) : 0 ≤ major a t :=
  add_nonneg (sub_nonneg.mpr ha') (mul_nonneg ha.le (norm_nonneg _))

theorem major_le {a : ℝ} (ha : 0 < a) (t : ℝ) : major a t ≤ 1 := by
  have h := norm_add_le 1 (wave t)
  rw [norm_one,wave_unit] at h
  unfold major
  nlinarith

theorem major_lt {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht' : t < 1) :
    major a t < 1 := by
  have h := strict_pair (wave_unit t) (wave_nontrivial ht ht')
  unfold major
  nlinarith

/-- A common majorant for digit laws giving mass at least a to both
zero and one. The laws at the other digits are unrestricted. -/
theorem shared {b : ℕ} (hb : 1 < b) {a : ℝ} (ha : 0 < a) (ha' : 2*a ≤ 1) :
    ∃ D : Noise b, D.phi = major a := by
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  let δ := 1 / ((b:ℝ)+1)
  have dp : 0 < δ := by
    unfold δ
    positivity
  have d1 : δ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hn : (Set.Icc δ (1-δ)).Nonempty := ⟨δ,le_rfl,by linarith⟩
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn hn (major_cont a).continuousOn
  have low := major_lt ha (dp.trans_le hu.1) (hu.2.trans_lt (by linarith : 1-δ < 1))
  have sm : ((b:ℝ)+1)*δ ≤ 1 := by
    unfold δ
    exact (mul_div_cancel₀ 1 (by positivity : (b:ℝ)+1 ≠ 0)).le
  have away : ∀ t : ℝ, major a u < major a t → ∃ z : ℤ, |t-z| < δ := by
    intro t ht
    have hf := Int.floor_add_fract t
    by_cases left : Int.fract t < δ
    · refine ⟨⌊t⌋, abs_lt.mpr ?_⟩
      constructor <;> linarith [Int.fract_nonneg t]
    by_cases right : 1-δ < Int.fract t
    · refine ⟨⌊t⌋+1, abs_lt.mpr ?_⟩
      push_cast
      constructor <;> linarith [Int.fract_lt_one t]
    have h := hmax (show Int.fract t ∈ Set.Icc δ (1-δ) from
      ⟨le_of_not_gt left,le_of_not_gt right⟩)
    have h' : major a (Int.fract t) ≤ major a u := h
    unfold major at h'
    rw [wave_fraction] at h'
    exact (ht.not_ge h').elim
  exact ⟨⟨major a,major_cont a,major_nn ha ha',major_le ha,δ,sm,
    major a u,major_nn ha ha' u,low,away⟩,rfl⟩

end Normality
