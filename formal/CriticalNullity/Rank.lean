import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! The radial integral in the projected difference kernel. In particular
the case of an integer critical rank cannot be discarded. -/

open Set Filter MeasureTheory
noncomputable section

namespace CriticalNullity

def radial (s q a R : ℝ) := ∫ x in a..R, (x : ℝ) ^ (s - q - 1)

lemma radial_lower {a R s q : ℝ} (ha : 1 ≤ a) (hR : a ≤ R) (hq : q ≤ s) :
    Real.log (R / a) ≤ radial s q a R := by
  have ap := zero_lt_one.trans_le ha
  have hp (x : ℝ) (hx : x ∈ uIcc a R) : x ≠ 0 := by
    rw [uIcc_of_le hR] at hx
    exact (ap.trans_le hx.1).ne'
  rw [← integral_one_div_of_pos ap (ap.trans_le hR)]
  apply intervalIntegral.integral_mono_on hR
  · exact (continuousOn_const.div continuousOn_id hp).intervalIntegrable
  · exact (continuousOn_id.rpow_const (p := s - q - 1)
      (fun x hx => Or.inl (hp x hx))).intervalIntegrable
  · intro x hx
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (ha.trans hx.1) (by linarith)

lemma radial_diverges {a s q : ℝ} (ha : 1 ≤ a) (hq : q ≤ s) :
    Tendsto (radial s q a) atTop atTop := by
  have loglim : Tendsto (fun R => Real.log (R / a)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_id.atTop_div_const (zero_lt_one.trans_le ha))
  apply tendsto_atTop_mono' atTop _ loglim
  filter_upwards [eventually_ge_atTop a] with R hR
  exact radial_lower ha hR hq

/-- After testing on a fixed bounded product, m is the mass of the
limiting measure and b the positive lower comparison constant. -/
theorem strict_rank {s q a m b K : ℝ} (ha : 1 ≤ a) (hm : 0 < m) (hb : 0 < b)
    (h : ∀ᶠ R in atTop, m * (b * radial s q a R) ≤ K) : s < q := by
  by_contra! hq
  have hlim := ((radial_diverges ha hq).const_mul_atTop hb).const_mul_atTop hm
  obtain ⟨R, hle, hgt⟩ := (h.and (hlim.eventually_gt_atTop K)).exists
  exact (not_lt.mpr hle) hgt

end CriticalNullity
