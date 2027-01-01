import RowWalk.Compound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Area and distortion of a pair of lines -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace RowWalk
open Matrix

section Area

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}

def area (x y : V) : ℝ := √(‖x‖^2 * ‖y‖^2 - (inner ℝ x y)^2)

theorem area_sq (x y : V) :
    (area x y)^2 = ‖x‖^2 * ‖y‖^2 - (inner ℝ x y)^2 := by
  unfold area
  apply Real.sq_sqrt
  rw [← mul_pow,sub_nonneg,← sq_abs (inner ℝ x y)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) _

lemma area_nonneg (x y : V) : 0 ≤ area x y := Real.sqrt_nonneg _

theorem area_bound (x y : V) : area x y ≤ ‖x‖ * ‖y‖ := by
  apply (sq_le_sq₀ (area_nonneg _ _) (by positivity)).mp
  rw [area_sq,mul_pow]
  exact sub_le_self _ (sq_nonneg _)

theorem area_unit (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : area x y ≤ 1 := by
  simpa [hx,hy] using area_bound x y

theorem area_scale {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : V) :
    area (a • x) (b • y) = a*b*area x y := by
  apply (sq_eq_sq₀ (area_nonneg _ _) (mul_nonneg (mul_nonneg ha hb) (area_nonneg _ _))).mp
  rw [area_sq,mul_pow _ (area x y),area_sq,norm_smul,norm_smul,
    Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,real_inner_smul_left,real_inner_smul_right]
  ring

theorem close_sign (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x-y‖ ≤ 2 * area x y ∨ ‖x+y‖ ≤ 2 * area x y := by
  have hs := area_nonneg x y
  have hh := area_sq x y
  rw [hx,hy] at hh
  have h₁ := abs_real_inner_le_norm x y
  rw [hx,hy,one_mul] at h₁
  rcases le_total 0 (inner ℝ x y) with hp|hn
  · left
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sub_sq_real,hx,hy,mul_pow,hh]
    nlinarith [abs_le.mp h₁]
  right
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_add_sq_real,hx,hy,mul_pow,hh]
  nlinarith [abs_le.mp h₁]

end Area

section LinearSize

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]

def op (B : Module.End ℝ V) : ℝ := ‖LinearMap.toContinuousLinearMap B‖

lemma op_nn (B : Module.End ℝ V) : 0 ≤ op B := norm_nonneg _

lemma op_le (B : Module.End ℝ V) (x : V) : ‖B x‖ ≤ op B * ‖x‖ :=
  (LinearMap.toContinuousLinearMap B).le_opNorm x

abbrev Action (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] := V ≃ₗ[ℝ] V

def bound (T : Action V) : ℝ := 1 + op T.toLinearMap + op T.symm.toLinearMap

variable (T : Action V)

lemma bound_one : 1 ≤ bound T :=
  (le_add_of_nonneg_right (op_nn _)).trans (le_add_of_nonneg_right (op_nn _))

lemma bound_pos : 0 < bound T := zero_lt_one.trans_le (bound_one T)

lemma bound_op : op T.toLinearMap ≤ bound T :=
  (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (op_nn _))

lemma norm_step (x : V) : ‖T x‖ ≤ bound T * ‖x‖ :=
  (op_le T.toLinearMap x).trans (mul_le_mul_of_nonneg_right (bound_op T) (norm_nonneg _))

lemma norm_back (x : V) : ‖x‖ ≤ bound T * ‖T x‖ := by
  have h := norm_step T.symm (T x)
  rw [T.symm_apply_apply] at h
  rwa [show bound T.symm = bound T by simp only [bound,T.symm_symm]; ring] at h

lemma norm_unit (hx : ‖x‖ = 1) : ‖T x‖ ≤ bound T := by
  simpa [hx] using norm_step T x

lemma norm_lower (hx : ‖x‖ = 1) : (bound T)⁻¹ ≤ ‖T x‖ := by
  rw [inv_le_iff_one_le_mul₀ (bound_pos T),mul_comm]
  exact hx.symm.trans_le (norm_back T x)

lemma norm_pos (hx : ‖x‖ = 1) : 0 < ‖T x‖ :=
  (inv_pos.mpr (bound_pos T)).trans_le (norm_lower T hx)

lemma log_bound (hx : ‖x‖ = 1) : |log ‖T x‖| ≤ log (bound T) := by
  have hh := log_le_log (inv_pos.mpr (bound_pos T)) (norm_lower T hx)
  rw [log_inv] at hh
  exact abs_le.mpr ⟨hh,log_le_log (norm_pos T hx) (norm_unit T hx)⟩

lemma norm_diff (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |‖T x‖ - ‖T y‖| ≤ bound T * (2 * area x y) := by
  rcases close_sign hx hy with h|h
  · apply le_trans (abs_norm_sub_norm_le _ _)
    rw [← map_sub]
    exact (norm_step T _).trans (mul_le_mul_of_nonneg_left h (bound_pos T).le)
  rw [← norm_neg (T y)]
  apply le_trans (abs_norm_sub_norm_le _ _)
  rw [sub_neg_eq_add,← map_add]
  exact (norm_step T _).trans (mul_le_mul_of_nonneg_left h (bound_pos T).le)

lemma log_diff_pos {a b K C : ℝ} (hp : 0 < a) (hq : 0 < b)
    (hk : 1 ≤ K * b) (hc : 0 ≤ C) (h : a-b ≤ C) : log a - log b ≤ K*C := by
  rw [← log_div hp.ne' hq.ne']
  apply (log_le_sub_one_of_pos (div_pos hp hq)).trans
  rw [div_sub_one hq.ne',div_le_iff₀ hq]
  exact h.trans ((le_mul_of_one_le_right hc hk).trans_eq (by ring))

theorem log_lip (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |log ‖T x‖ - log ‖T y‖| ≤ 2*(bound T)^2 * area x y := by
  have hb := bound_pos T
  have hd := area_nonneg x y
  have hh := abs_le.mp (norm_diff T hx hy)
  rw [show 2*bound T^2 * area x y = bound T * (bound T * (2 * area x y)) by ring]
  apply abs_sub_le_iff.mpr
  exact ⟨log_diff_pos (norm_pos T hx) (norm_pos T hy)
    (hy.symm.trans_le (norm_back T y)) (by positivity) hh.2,
    log_diff_pos (norm_pos T hy) (norm_pos T hx)
    (hx.symm.trans_le (norm_back T x)) (by positivity) (by linarith only [hh])⟩

end LinearSize

section Width

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}

def Width (T : Action V) (a : ℝ) :=
  ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → area (T x) (T y) ≤ a

theorem shear (x y : V) (t : ℝ) : area x (y - t • x) = area x y := by
  apply (sq_eq_sq₀ (area_nonneg _ _) (area_nonneg _ _)).mp
  rw [area_sq,area_sq,norm_sub_sq_real,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm y x,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem residual (hx : ‖x‖ = 1) (y : V) : ‖y - (inner ℝ x y) • x‖ = area x y := by
  apply (sq_eq_sq₀ (norm_nonneg _) (area_nonneg _ _)).mp
  rw [area_sq,norm_sub_sq_real,real_inner_smul_right,
    real_inner_comm y x,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hx]
  ring

def normalize (x : V) := ‖x‖⁻¹ • x

theorem normalized (hx : x ≠ 0) : ‖normalize x‖ = 1 := by
  rw [normalize,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem recover_norm (x : V) : ‖x‖ • normalize x = x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [normalize,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

variable {T : Action V} {a : ℝ}

theorem Width.right (h : Width T a) (hx : ‖x‖ = 1) (y : V) :
    area (T x) (T y) ≤ a * ‖y‖ := by
  by_cases hy : y = 0
  · simp [hy,area]
  have hs : area (T x) (T y) = 1*‖y‖ * area (T x) (T (normalize y)) := by
    rw [← area_scale zero_le_one (norm_nonneg _),one_smul,← map_smul,recover_norm]
  rw [hs,one_mul,mul_comm a]
  exact mul_le_mul_of_nonneg_left (h _ _ hx (normalized hy)) (norm_nonneg _)

theorem Width.ratio (h : Width T a) (hx : ‖x‖ = 1) (y : V) :
    area (T x) (T y) ≤ a * area x y := by
  have hs := h.right hx (y - (inner ℝ x y) • x)
  rwa [map_sub,map_smul,shear,residual hx] at hs

variable [FiniteDimensional ℝ V]

theorem basic_width (T : Action V) : Width T (bound T ^ 2) := by
  intro x y hx hy
  rw [sq]
  exact (area_bound _ _).trans (mul_le_mul (norm_unit T hx) (norm_unit T hy)
    (norm_nonneg _) (bound_pos T).le)

end Width

end RowWalk
end
