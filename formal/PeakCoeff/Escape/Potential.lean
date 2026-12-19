import PeakCoeff.Escape.Nearby

/-! Resolvent of a constant return branch. All arguments are real
displacements, without a neighborhood or eventual assumption. -/

noncomputable section
namespace PeakEscape
open PeakDigits PeakWindow Real Filter Topology

def train (s r : ℕ) (x : ℝ) (k : ℕ) :=
  fixed s r + (weight s r)^k*(x-fixed s r)
def gain (s r : ℕ) (δ x : ℝ) (k : ℕ) :=
  reward s δ (train s r x k) - reward s δ (fixed s r)
def potential (s r : ℕ) (δ x : ℝ) := ∑' k : ℕ, gain s r δ x k

theorem train_zero (s r : ℕ) (x : ℝ) : train s r x 0=x := by
  rw [train,pow_zero]
  ring

theorem fixed_zero (s r : ℕ) (δ : ℝ) : potential s r δ (fixed s r)=0 := by
  simp [potential,gain,train]

variable {s r : ℕ} (hs : 3≤s) (hr : 0<r)
include hs hr

theorem train_one (x : ℝ) (k : ℕ) :
    train s r (gapMap s r x) k=train s r x (k+1) := by
  have hf := fixed_eq hs hr
  rw [gap_formula] at hf
  rw [train,train,gap_formula,pow_succ]
  linear_combination (weight s r)^k * hf

theorem train_last (x : ℝ) (k : ℕ) :
    gapMap s r (train s r x k) = train s r x (k+1) := by
  have hf := fixed_eq hs hr
  rw [gap_formula] at hf
  rw [train,train,gap_formula,pow_succ]
  linear_combination hf

omit hr in
theorem gains_bound (δ x y : ℝ) (k : ℕ) :
    |gain s r δ x k-gain s r δ y k| ≤ (2*rate s*|x-y|)*(weight s r)^k := by
  rw [gain,gain,sub_sub_sub_cancel_right]
  refine (return_lipschitz hs δ _ _).trans ?_
  rw [train,train,add_sub_add_left_eq_sub,←mul_sub,sub_sub_sub_cancel_right,
    abs_mul,abs_of_pos (pow_pos (weight_pos hs r) _)]
  exact le_of_eq (by ring)

theorem gain_series (δ x : ℝ) : Summable (gain s r δ x) := by
  have hg := (hasSum_geometric_of_lt_one (weight_pos hs r).le (weight_lt hs hr)).mul_left
    (2*rate s*|x-fixed s r|)
  refine hg.summable.of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs]
  simpa only [show gain s r δ (fixed s r) k=0 by simp [gain,train],sub_zero]
    using gains_bound (r:=r) hs δ x (fixed s r) k

theorem potential_bound (δ x y : ℝ) :
    |potential s r δ x-potential s r δ y| ≤
      (2*rate s*|x-y|)*(1-weight s r)⁻¹ := by
  have hx := gain_series hs hr δ x
  have hy := gain_series hs hr δ y
  have hg := (hasSum_geometric_of_lt_one (weight_pos hs r).le (weight_lt hs hr)).mul_left
    (2*rate s*|x-y|)
  rw [potential,potential,←hx.tsum_sub hy,←Real.norm_eq_abs,←hg.tsum_eq]
  have hu := (hx.sub hy).norm
  refine (norm_tsum_le_tsum_norm hu).trans ?_
  exact hu.tsum_le_tsum (fun k => by
    rw [Real.norm_eq_abs]
    exact gains_bound (r:=r) hs δ x y k) hg.summable

theorem potential_continuous (δ : ℝ) : Continuous (potential s r δ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hf : Tendsto (fun y => |y-x|) (𝓝 x) (𝓝 0) := by
    simpa using ((show Tendsto (fun y : ℝ => y) (𝓝 x) (𝓝 x) from tendsto_id).sub_const x).abs
  have ht := (hf.const_mul (2*rate s)).mul_const (1-weight s r)⁻¹
  rw [mul_zero,zero_mul] at ht
  exact squeeze_zero (fun y => norm_nonneg _)
    (fun y => by rw [Real.norm_eq_abs]; exact potential_bound hs hr δ y x) ht

theorem potential_step (δ x : ℝ) :
    potential s r δ x = reward s δ x - reward s δ (fixed s r) +
      potential s r δ (gapMap s r x) := by
  have he (k : ℕ) : gain s r δ x (k+1)=gain s r δ (gapMap s r x) k := by
    rw [gain,gain,train_one hs hr]
  rw [potential,(gain_series hs hr δ x).tsum_eq_zero_add]
  simp only [he, potential,show gain s r δ x 0=reward s δ x - reward s δ (fixed s r)
    by rw [gain,train_zero]]

end PeakEscape
