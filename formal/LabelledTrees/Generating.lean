import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite comparison for the generating function

At criticality the ordinary number of paths following a fixed word
has generating function obtained by iterating the binomial polynomial.
We use the displacement from the fixed point 1 as the variable. The
majorant and minorant are linear fractional functions.
-/

namespace LabelledTrees

noncomputable section

def varianceHalf (M : ℕ) : ℝ := ((M : ℝ) - 1) / (2 * M)

def binomialStep (M : ℕ) (u : ℝ) : ℝ := (1 + u / M) ^ M - 1

def binomialSlope (M : ℕ) (u : ℝ) : ℝ := (1 + u / M) ^ (M - 1)

def flow (a u : ℝ) : ℝ := u / (1 - a * u)

def slope (a u : ℝ) : ℝ := 1 / (1 - a * u) ^ 2

def lowerRate (a L : ℝ) : ℝ := a / (1 + 2 * a * L)

theorem varianceHalf_pos {M : ℕ} (hM : 2 ≤ M) : 0 < varianceHalf M := by
  have hm : (1 : ℝ) < M := by exact_mod_cast (show 1 < M from hM)
  exact div_pos (sub_pos.mpr hm) (by linarith)

theorem binomial_deriv {M : ℕ} (hM : 2 ≤ M) (x : ℝ) :
    HasDerivAt (binomialStep M) (binomialSlope M x) x := by
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h := ((((hasDerivAt_id' x).div_const (M : ℝ)).const_add 1).fun_pow M).sub_const 1
  unfold binomialStep binomialSlope
  convert h using 1
  field_simp

theorem flow_deriv {a x : ℝ} (h : a * x < 1) :
    HasDerivAt (flow a) (slope a x) x := by
  have hd := ((hasDerivAt_id' x).const_mul a).const_sub 1
  have ht := (hasDerivAt_id' x).fun_div hd (sub_pos.mpr h).ne'
  unfold flow slope
  convert ht using 1
  ring

theorem slope_upper {M : ℕ} (hM : 2 ≤ M) {x : ℝ} (hx : 0 ≤ x)
    (hx' : varianceHalf M * x < 1) : binomialSlope M x ≤ slope (varianceHalf M) x := by
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have he : (((M - 1 : ℕ) : ℝ) * (x / M)) = varianceHalf M * x + varianceHalf M * x := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    unfold varianceHalf
    field_simp
    ring
  have h1 : 1 + x / M ≤ Real.exp (x / M) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h2 : 1 - varianceHalf M * x ≤ (Real.exp (varianceHalf M * x))⁻¹ := by
    rw [← Real.exp_neg, sub_eq_add_neg, add_comm]
    exact Real.add_one_le_exp _
  have h3 : Real.exp (varianceHalf M * x) ≤ 1 / (1 - varianceHalf M * x) := by
    rw [le_div_iff₀ (sub_pos.mpr hx'), mul_comm]
    rw [← one_div] at h2
    exact (le_div_iff₀ (Real.exp_pos _)).mp h2
  unfold binomialSlope slope
  apply (pow_le_pow_left₀ (by positivity) h1 (M - 1)).trans
  rw [← Real.exp_nat_mul, he, Real.exp_add, ← sq]
  simpa using pow_le_pow_left₀ (Real.exp_pos _).le h3 2

theorem lowerRate_bounds {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    0 < lowerRate a L ∧ lowerRate a L ≤ a := by
  unfold lowerRate
  exact ⟨by positivity, div_le_self ha.le (le_add_of_nonneg_right (by positivity))⟩

theorem slope_lower {M : ℕ} (hM : 2 ≤ M) {x L : ℝ} (hx : 0 ≤ x) (hL : x ≤ L) :
    slope (lowerRate (varianceHalf M) L) x ≤ binomialSlope M x := by
  let a := varianceHalf M
  have ha : 0 < a := varianceHalf_pos hM
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have ht : 1 + 2 * a * x ≤ binomialSlope M x := by
    have he : 2 * a * x = ((M - 1 : ℕ) : ℝ) * (x / M) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      unfold a varianceHalf
      field_simp
    rw [he]
    exact one_add_mul_le_pow (by linarith [show 0 ≤ x / M by positivity]) (M - 1)
  have hpx : 0 ≤ a * x := mul_nonneg ha.le hx
  have hp : 0 < 1 + 2 * a * x := by positivity
  let s := (1 + a * x) / (1 + 2 * a * x)
  have hs : 0 < s := by unfold s; positivity
  have hd : s ≤ 1 - lowerRate a L * x := by
    have he : s = 1 - a / (1 + 2 * a * x) * x := by unfold s; field_simp; ring
    rw [he]
    have hden : 1 + 2 * a * x ≤ 1 + 2 * a * L := by nlinarith
    exact sub_le_sub_left
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ha.le hp hden) hx) _
  apply le_trans _ ht
  unfold slope
  apply le_trans (div_le_div_of_nonneg_left zero_le_one (pow_pos hs 2)
    (pow_le_pow_left₀ hs.le hd 2))
  unfold s
  field_simp
  nlinarith [sq_nonneg (a * x)]

/-- Integrate a pointwise derivative comparison on a closed interval. -/
theorem compare_at {f g f' g' : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf : ∀ t ∈ Set.Icc 0 x, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Set.Icc 0 x, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ Set.Icc 0 x, f' t ≤ g' t) (h0 : f 0 = g 0) :
    f x ≤ g x := by
  have hd : ∀ t ∈ Set.Icc 0 x,
      HasDerivAt (fun y ↦ g y - f y) (g' t - f' t) t :=
    fun t ht ↦ (hg t ht).fun_sub (hf t ht)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) x)
    (f := fun y ↦ g y - f y) (f' := fun t ↦ g' t - f' t)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ sub_nonneg.mpr (h t (interior_subset ht)))
  have hr := hm (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simpa only [h0, sub_self, sub_nonneg] using hr

end

end LabelledTrees
