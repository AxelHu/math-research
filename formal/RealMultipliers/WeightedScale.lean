import RealMultipliers.WeightedWindow

/-! Invert the inequalities n r^k ≶ C k up to an additive constant
in the integer window. Here the real-valued center is evaluated only
at lengths with log n at least one. -/

noncomputable section
open Filter Topology
namespace RealMultipliers.WeightedScale
variable {r α n L U x : ℝ} {k : ℕ}

def center (α n : ℝ) : ℝ := (Real.log n - Real.log (Real.log n))/α

theorem log_half (hx : 0 < x) : Real.log x ≤ x/2 := by
  have h := Real.log_le_sub_one_of_pos (half_pos hx)
  rw [Real.log_div hx.ne' (by norm_num)] at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem center_bounds (ha : 0 < α) (hu : 1 ≤ Real.log n) :
    Real.log n/(2*α) ≤ center α n ∧ center α n ≤ Real.log n/α := by
  unfold center
  constructor
  · rw [show Real.log n/(2*α) = (Real.log n/2)/α by ring]
    exact div_le_div_of_nonneg_right (by linarith [log_half (zero_lt_one.trans_le hu)]) ha.le
  · exact div_le_div_of_nonneg_right (sub_le_self _ (Real.log_nonneg hu)) ha.le

theorem rate (hr : 0 < r) (ha : 0 < α) (hα : -Real.log r = α)
    (hn : 0 < n) (hu : 1 ≤ Real.log n) (k : ℕ) :
    n*r^k = Real.log n * Real.exp (α*(center α n - k)) := by
  have hv := zero_lt_one.trans_le hu
  have he : α*(center α n - k) = Real.log n - Real.log (Real.log n) + k*Real.log r := by
    unfold center
    rw [mul_sub, mul_div_cancel₀ _ ha.ne', ← hα]
    ring
  rw [he, Real.exp_add, Real.exp_sub, Real.exp_log hn, Real.exp_log hv,
    Real.exp_nat_mul, Real.exp_log hr]
  field_simp

theorem invert (hr : 0 < r) (ha : 0 < α) (hα : -Real.log r = α)
    (hL : 0 < L) (hU : 0 < U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℝ, 0 < n → 1 ≤ Real.log n → ∀ k : ℕ,
      (center α n + B ≤ k → n ≤ L*k/r^k) ∧
      ((k:ℝ) ≤ center α n - B → U*k/r^k ≤ n) := by
  let B := (2*α/L + U/α)/α
  have hb : 0 ≤ B := by unfold B; positivity
  have he : 2*α/L + U/α ≤ Real.exp (α*B) := by
    unfold B
    rw [mul_div_cancel₀ _ ha.ne']
    linarith [Real.add_one_le_exp (2*α/L + U/α)]
  refine ⟨B,hb,?_⟩
  intro n hn hu k
  have ht := rate hr ha hα hn hu k
  have hv := zero_lt_one.trans_le hu
  obtain ⟨h1,h2⟩ := center_bounds ha hu
  constructor
  · intro hk
    rw [le_div_iff₀ (by positivity), ht]
    have hx := Real.exp_le_exp.mpr (show α*(center α n - k) ≤ -(α*B) by
      nlinarith)
    rw [Real.exp_neg] at hx
    apply (mul_le_mul_of_nonneg_left hx hv.le).trans
    have hl : 2*α/L ≤ Real.exp (α*B) :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ U/α)).trans he
    apply le_trans _ (mul_le_mul_of_nonneg_left (show Real.log n/(2*α) ≤ k by linarith) hL.le)
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hg := mul_le_mul_of_nonneg_left hl (show 0 ≤ L*(Real.log n/(2*α)) by positivity)
    apply le_trans _ hg
    exact le_of_eq (by field_simp)
  · intro hk
    rw [div_le_iff₀ (by positivity), ht]
    have hx := Real.exp_le_exp.mpr (show α*B ≤ α*(center α n - k) by nlinarith)
    have hu' : U/α ≤ Real.exp (α*B) :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ 2*α/L)).trans he
    apply le_trans _ (mul_le_mul_of_nonneg_left (hu'.trans hx) hv.le)
    apply (mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ Real.log n/α by linarith) hU.le).trans
    exact le_of_eq (by ring)

end RealMultipliers.WeightedScale
