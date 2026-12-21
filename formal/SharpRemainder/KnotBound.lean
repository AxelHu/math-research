import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint reduction on the last interval of the two-atom lower profile

The square root enters the secant slope with a nonpositive coefficient.
Its monotonicity gives a quantitative gap above the endpoint chord.
-/

noncomputable section

namespace SharpRemainder.KnotBound

def H (c h d x : ℝ) := c + h * x - d * x ^ 2

def m (P ρ t x : ℝ) := P - (P - ρ) * t / x

def g (ρ b z : ℝ) := (z - ρ) * (2 * ρ - z - b * Real.sqrt (z - ρ))

def D (c h d a P ρ b t x : ℝ) :=
  H c h d x + a * x ^ 2 * g ρ b (m P ρ t x)

def slope (h d a P ρ b t x : ℝ) :=
  h - d * (x + t) +
    a * (P - ρ) * ((2 * ρ - P) * x + (P - ρ) * t -
      b * Real.sqrt (x * (P - ρ) * (x - t)))

variable {c h d a P ρ b t x y : ℝ}

/-- At zero the correction vanishes by its quadratic prefactor. -/
theorem left_endpoint : D c h d a P ρ b t t = H c h d t := by
  by_cases ht : t = 0
  · simp [ht, D]
  · simp [D, g, m, mul_div_cancel_right₀ _ ht]

theorem difference (hx : 0 < x) :
    D c h d a P ρ b t x - H c h d t = (x - t) * slope h d a P ρ b t x := by
  let z := m P ρ t x
  have hz : x * (z - ρ) = (P - ρ) * (x - t) := by
    unfold z m
    field_simp
    ring
  have hlin : x * (2 * ρ - z) = (2 * ρ - P) * x + (P - ρ) * t := by
    linarith only [hz]
  have hroot : x * Real.sqrt (z - ρ) = Real.sqrt (x * (P - ρ) * (x - t)) := by
    rw [mul_assoc x (P - ρ), ← hz, ← mul_assoc, ← sq,
      Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have hcorr : x ^ 2 * g ρ b z = (P - ρ) * (x - t) *
      ((2 * ρ - P) * x + (P - ρ) * t - b * Real.sqrt (x * (P - ρ) * (x - t))) := by
    calc
      _ = x * (z - ρ) * (x * (2 * ρ - z) - b * (x * Real.sqrt (z - ρ))) := by
        unfold g
        ring
      _ = _ := by rw [hz, hlin, hroot]
  change H c h d x + a * x ^ 2 * g ρ b z - H c h d t = _
  rw [mul_assoc a, hcorr]
  unfold H slope
  ring

theorem secant (ht : 0 ≤ t) (htx : t < x) :
    (D c h d a P ρ b t x - H c h d t) / (x - t) = slope h d a P ρ b t x := by
  rw [difference (ht.trans_lt htx), mul_div_cancel_left₀ _ (sub_pos.mpr htx).ne']

/-- The square-root term can only increase the drop of the secant slope. -/
theorem slope_drop (hP : ρ ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (htx : t ≤ x) (hxy : x ≤ y) :
    (d - a * (P - ρ) * (2 * ρ - P)) * (y - x) ≤
      slope h d a P ρ b t x - slope h d a P ρ b t y := by
  have hgap := sub_nonneg.mpr hP
  have harg : x * (P - ρ) * (x - t) ≤ y * (P - ρ) * (y - t) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hxy hgap) (sub_le_sub_right hxy t)
      (sub_nonneg.mpr htx) (mul_nonneg ((ht.trans htx).trans hxy) hgap)
  have hterm := mul_nonneg (mul_nonneg (mul_nonneg ha hgap) hb)
    (sub_nonneg.mpr (Real.sqrt_le_sqrt harg))
  unfold slope
  linarith only [hterm]

/-- Strict decrease of the slopes measured from the fixed left endpoint. -/
theorem secants_strict (hP : ρ ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a * (P - ρ) * (2 * ρ - P) < d)
    (ht : 0 ≤ t) (htx : t < x) (hxy : x < y) :
    (D c h d a P ρ b t y - H c h d t) / (y - t) <
      (D c h d a P ρ b t x - H c h d t) / (x - t) := by
  rw [secant ht (htx.trans hxy), secant ht htx]
  exact sub_pos.mp ((mul_pos (sub_pos.mpr hd) (sub_pos.mpr hxy)).trans_le
    (slope_drop hP ha hb ht htx.le hxy.le))

/-- The explicit chord remainder also holds when its coefficient is nonpositive. -/
theorem chord_lower (hP : ρ ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (ht1 : t < 1) (htx : t ≤ x) (hx1 : x ≤ 1) :
    ((1 - x) * H c h d t + (x - t) * D c h d a P ρ b t 1) / (1 - t) +
      (x - t) * (1 - x) * (d - a * (P - ρ) * (2 * ρ - P)) ≤
      D c h d a P ρ b t x := by
  have hden := sub_pos.mpr ht1
  rcases htx.eq_or_lt with he | htx
  · subst x
    rw [left_endpoint]
    simp [mul_div_cancel_left₀ _ hden.ne']
  have hdrop := slope_drop (h := h) (d := d) hP ha hb ht htx.le hx1
  have hscaled := mul_le_mul_of_nonneg_left hdrop
    (mul_nonneg (sub_nonneg.mpr htx.le) hden.le)
  rw [← le_sub_iff_add_le, div_le_iff₀ hden]
  rw [eq_add_of_sub_eq (difference (t := t) (ht.trans_lt htx)),
      eq_add_of_sub_eq (difference (t := t) zero_lt_one)]
  linarith only [hscaled]

theorem above_chord (hP : ρ ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a * (P - ρ) * (2 * ρ - P) < d)
    (ht : 0 ≤ t) (htx : t < x) (hx1 : x < 1) :
    ((1 - x) * H c h d t + (x - t) * D c h d a P ρ b t 1) / (1 - t) <
      D c h d a P ρ b t x := by
  have hpos := mul_pos (mul_pos (sub_pos.mpr htx) (sub_pos.mpr hx1)) (sub_pos.mpr hd)
  exact (lt_add_of_pos_right _ hpos).trans_le
    (chord_lower hP ha hb ht (htx.trans hx1) htx.le hx1.le)

theorem above_min (hP : ρ ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a * (P - ρ) * (2 * ρ - P) < d)
    (ht : 0 ≤ t) (htx : t < x) (hx1 : x < 1) :
    min (H c h d t) (D c h d a P ρ b t 1) < D c h d a P ρ b t x := by
  apply lt_of_le_of_lt _ (above_chord hP ha hb hd ht htx hx1)
  apply (le_div_iff₀ (sub_pos.mpr (htx.trans hx1))).2
  let L := H c h d t
  let R := D c h d a P ρ b t 1
  calc
    _ = (1 - x) * min L R + (x - t) * min L R := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left L R) (sub_nonneg.mpr hx1.le))
      (mul_le_mul_of_nonneg_left (min_le_right L R) (sub_nonneg.mpr htx.le))

/-- Testing a lower bound on the entire last interval reduces to the two endpoints. -/
theorem endpoint_test (hP : ρ ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a * (P - ρ) * (2 * ρ - P) < d) (ht : 0 ≤ t) (ht1 : t < 1) :
    (∀ x ∈ Set.Icc t 1, y ≤ D c h d a P ρ b t x) ↔
      y ≤ H c h d t ∧ y ≤ D c h d a P ρ b t 1 := by
  constructor
  · intro htest
    exact ⟨left_endpoint ▸ htest t ⟨le_rfl, ht1.le⟩, htest 1 ⟨ht1.le, le_rfl⟩⟩
  · rintro ⟨hl, hr⟩ x ⟨htx, hx1⟩
    rcases htx.eq_or_lt with he | htx
    · subst x
      rwa [left_endpoint]
    rcases hx1.eq_or_lt with he | hx1
    · exact he.symm ▸ hr
    exact (le_min hl hr).trans (above_min hP ha hb hd ht htx hx1).le

/-- Comparison on the interval between two reciprocal knots, including both ends. -/
theorem reciprocal_bound {k : ℝ} (hk : 1 ≤ k)
    (hlo : 1 / (k + 1) ≤ x) (hhi : x ≤ 1 / k) :
    g (1 / (k + 1)) ((k - 1) / Real.sqrt (k * (k + 1))) x ≤
      (x - 1 / (k + 1)) * (1 - k * x) := by
  let ρ := 1 / (k + 1)
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hK : 0 < k * (k + 1) := by positivity
  have hz : 0 ≤ x - ρ := sub_nonneg.mpr hlo
  have hρ : (k + 1) * ρ = 1 := by
    unfold ρ
    field_simp
  have hwidth : (x - ρ) * (k * (k + 1)) ≤ 1 := by
    calc
      _ ≤ (1 / k - ρ) * (k * (k + 1)) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right hhi ρ) hK.le
      _ = 1 := by
        unfold ρ
        field_simp
        ring
  have hroot := (Real.sqrt_le_sqrt hwidth).trans_eq Real.sqrt_one
  rw [Real.sqrt_mul hz] at hroot
  have hs : (x - ρ) * Real.sqrt (k * (k + 1)) ≤ Real.sqrt (x - ρ) := by
    calc
      _ = Real.sqrt (x - ρ) * (Real.sqrt (x - ρ) * Real.sqrt (k * (k + 1))) := by
        rw [← mul_assoc, Real.mul_self_sqrt hz]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg (x - ρ))
  have hcorr : (k - 1) * (x - ρ) ≤ (k - 1) / Real.sqrt (k * (k + 1)) * Real.sqrt (x - ρ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hK), mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hk)
  unfold g
  apply mul_le_mul_of_nonneg_left _ hz
  linarith only [hcorr, hρ]

end SharpRemainder.KnotBound
