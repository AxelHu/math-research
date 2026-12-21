import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

/-! Exponent arithmetic for the circle and the retained trace.
Decimals throughout are exact rational numbers in ℝ. -/

noncomputable section
namespace CircleLists.Parameters

def low : ℝ := 0.169
def high : ℝ := 0.8029
def stop : ℝ := 0.48595
def keep : ℝ := 0.01401
def traceLoss : ℝ := 0.30998
def lineLoss : ℝ := 0.000117

theorem constants :
    low + high = 2 * stop ∧
    lineLoss = 0.00002 + 0.000001 / 3 + 2 * (0.00002 + 0.000125) / 3 ∧
    0.00005 * 3380 = low ∧
    0.00005 * 3381 < stop ∧
    0.00005 * 12 ≤ 6 * lineLoss ∧
    6 * lineLoss = 0.000702 ∧
    1 - high + 8 * keep + 6 * lineLoss < traceLoss := by
  norm_num [low, high, stop, keep, lineLoss, traceLoss]

/-- Exponents are in units of log N. The two terms correspond to the
ordinary inverse-frequency ball and to the last spatial resolution. -/
theorem line_saving {x : ℝ} (hl : low ≤ x) (hh : x ≤ high) :
    max (lineLoss - x / 6) (lineLoss + x / 6 - stop / 3) <
      -2 * keep - 0.00002 := by
  unfold low at hl
  unfold high at hh
  unfold lineLoss stop keep
  exact max_lt (by linarith) (by linarith)

theorem short_line {x : ℝ} (hh : x ≤ 0.16905) :
    lineLoss + x / 6 - stop / 3 ≤ lineLoss - x / 6 := by
  unfold stop
  linarith

theorem inversion {h w : ℝ} (hw : 0.000075 - h / 2 ≤ w) (hs : -1 / 2 ≤ w) :
    -w - 5000 * (h + 2 * w) ≤ -0.1 ∧
    -220 * (h + 2 * w) ≤ -0.033 ∧
    -0.033 < -2 * keep - 0.00002 := by
  unfold keep
  constructor
  · linarith
  exact ⟨by linarith, by norm_num⟩

theorem active {a c v f : ℝ} (ha : a < c) (hv : v ≤ 1)
    (hf : (1 / 2 + c) * v ≤ f)
    (hs : f + (1 - v) / 2 < 1 / 2 + a + 4 * ((c - a) / 100000)) :
    0 < c ∧ (c - a) / (2 * c) < 1 - v ∧
    1 / 2 + a + 4 * ((c - a) / 100000) - (f + (1 - v) / 2) ≤ c * (1 - v) := by
  have hc : 0 < c := by
    by_contra! h
    have h1 := mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hv)
    linarith
  refine ⟨hc, ?_, by linarith⟩
  rw [div_lt_iff₀ (by positivity : 0 < 2 * c)]
  linarith

theorem active_error {c x : ℝ} (hc : c ≤ 0.014) (hx : x ≤ stop) :
    c + 0.000001 + x - 1 / 2 ≤ -0.000049 ∧ c < keep := by
  unfold stop at hx
  unfold keep
  exact ⟨by linarith, by linarith⟩

theorem recovery {s a c A γ : ℝ} (hs : s = 3 / 2 - a)
    (ha : a ≤ c) (hc : c ≤ 0.014) (hA : A ≤ c) (hg : γ ≤ traceLoss) :
    -(1 / 2 + A) / 2 + A + γ / 2 + (2 - s) / 6 + 0.00001 ≤ -7 / 3000 := by
  unfold traceLoss at hg
  linarith

end CircleLists.Parameters
