import ExactProfiles.Excess
import Mathlib.Tactic.Positivity

/-! Placing the corner at an arbitrary relative location and optimizing
over that location for a fixed entropy ceiling. -/

namespace ExactProfiles

noncomputable section

def lowRate (a v : ℝ) : ℝ := (1 - v) / (1 - v + a * v)

def peak (d a v : ℝ) : ℝ := d * a * v * (1 - v) / (1 - v + a * v)

variable {F B : ℝ → ℝ} {d a u v : ℝ}

theorem place_corner (hd : 0 < d) (ha : 0 < a) (hu : 0 < u)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hF : Corner F d (d * lowRate a v) (d * (1 - (1 - a) * lowRate a v) / u))
    (hB : Corner B d (d * lowRate a v) (d * (1 - lowRate a v) / u)) :
    (∀ c, 0 < c → (F c < B c ↔ c < u)) ∧
    B (v * u) - F (v * u) = peak d a v ∧
    ∀ c, 0 ≤ c → c ≠ v * u → B c - F c < peak d a v := by
  obtain ⟨hv, hv1⟩ := hv
  have hv' := sub_pos.mpr hv1
  have hdv : 0 < 1 - v + a * v := add_pos hv' (mul_pos ha hv)
  let r := lowRate a v
  let s := d * (1 - r) / u
  let t := d * (1 - (1 - a) * r) / u
  have hr : 0 < r := div_pos hv' hdv
  have hr1 : r < 1 := (div_lt_one hdv).mpr (lt_add_of_pos_right _ (mul_pos ha hv))
  have hf : d * r < d := mul_lt_of_lt_one_right hd hr1
  have hs : 0 < s := div_pos (mul_pos hd (sub_pos.mpr hr1)) hu
  have hst : s < t := by
    apply (div_lt_div_iff_of_pos_right hu).mpr
    exact mul_lt_mul_of_pos_left (by nlinarith [mul_pos ha hr]) hd
  have ht := hs.trans hst
  have hu' : (d - d * r) / s = u := by
    apply (div_eq_iff hs.ne').mpr
    unfold s
    field_simp
  have hvu : (d - d * r) / t = v * u := by
    apply (div_eq_iff ht.ne').mpr
    unfold t r lowRate
    field_simp
    ring
  have hvp : (t - s) * (v * u) = peak d a v := by
    unfold t s r lowRate peak
    field_simp
    ring
  have hmax := unique_maximum hB hF hf hs hst
  change B ((d - d * r) / t) - F ((d - d * r) / t) =
      (t - s) * ((d - d * r) / t) ∧ _ at hmax
  rw [hvu, hvp] at hmax
  refine ⟨?_, hmax.1, ?_⟩
  · intro c hc
    exact (strict_interval hB hF hf hs hst hc).trans (iff_of_eq (congrArg (fun z => c < z) hu'))
  · intro c hc hne
    rw [← hmax.1]
    exact hmax.2 c hc hne

/-- The unused part of the fixed-ceiling bound is a single square. -/
theorem peak_deficit {b : ℝ} (hb : 0 < b) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    d * b ^ 2 / (1 + b) ^ 2 - peak d (b ^ 2) v =
      d * b ^ 2 * (1 - (1 + b) * v) ^ 2 /
        ((1 + b) ^ 2 * (1 - v + b ^ 2 * v)) := by
  obtain ⟨h0, h1⟩ := hv
  have ht := sub_pos.mpr h1
  have hden : 0 < 1 - v + b ^ 2 * v := by positivity
  unfold peak
  field_simp
  ring

theorem peak_maximizer {b : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    peak d (b ^ 2) v ≤ d * b ^ 2 / (1 + b) ^ 2 ∧
    (peak d (b ^ 2) v = d * b ^ 2 / (1 + b) ^ 2 ↔ v = 1 / (1 + b)) := by
  have he := peak_deficit (d := d) hb hv
  obtain ⟨h0, h1⟩ := hv
  have ht := sub_pos.mpr h1
  have hden : 0 < (1 + b) ^ 2 * (1 - v + b ^ 2 * v) := by positivity
  constructor
  · rw [← sub_nonneg, he]
    exact div_nonneg (by positivity) hden.le
  · rw [eq_comm, ← sub_eq_zero, he, div_eq_zero_iff]
    simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
      hd.ne', hb.ne', hden.ne', false_or, or_false]
    rw [eq_div_iff (by positivity : 1 + b ≠ 0)]
    constructor <;> intro h <;> linarith

end
end ExactProfiles
