import GaussianPins.Series
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The inverse base-m reading

The reading of all digits onto [0,1] has exponent log m / log N.
This proves the strict lower dimension inequality using Metric.dimH.
-/
open Metric Set
open scoped NNReal ENNReal
noncomputable section
namespace GaussianPins.System
variable {m : ℕ} (S : System m) {g : ℝ}

lemma gap_after (hg : S.Spaced g) (n : ℕ) (x y : ℕ → Fin m)
    (h : ∀ j < n, x j = y j) (e : x n ≠ y n) :
    (S.N ^ n)⁻¹ * g ≤ dist (S.code x) (S.code y) := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, inv_one, one_mul, S.shift x, S.shift y]
    exact S.first_gap hg e (mem_range_self _) (mem_range_self _)
  | succ n ih =>
    have hi := ih (fun i => x (i+1)) (fun i => y (i+1))
      (fun i hi => h _ (Nat.succ_lt_succ hi)) e
    rw [S.shift x, S.shift y, h 0 (Nat.succ_pos _), S.similarity,
      pow_succ, mul_inv_rev, mul_assoc]
    exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr S.pos.le)

lemma code_injective (hg : S.Spaced g) : Function.Injective S.code := by
  intro x y e
  by_contra h
  have ex : ∃ n, x n ≠ y n := Function.ne_iff.mp h
  have hi := S.gap_after hg (Nat.find ex) x y
    (fun i hi => not_not.mp (Nat.find_min ex hi)) (Nat.find_spec ex)
  rw [e,dist_self] at hi
  exact (not_lt_of_ge hi) (mul_pos (inv_pos.mpr (pow_pos S.pos _)) hg.1)

lemma reading_bound (hg : S.Spaced g) {a : ℝ} (ha : 0 < a) (hm : S.N ^ a = m)
    (x y : ℕ → Fin m) :
    dist (Real.ofDigits x) (Real.ofDigits y) ≤
      g⁻¹ ^ a * dist (S.code x) (S.code y) ^ a := by
  by_cases h : x = y
  · subst y
    rw [dist_self,dist_self, Real.zero_rpow ha.ne',mul_zero]
  have ex : ∃ n, x n ≠ y n := Function.ne_iff.mp h
  let n := Nat.find ex
  have hn : ∀ i < n, x i = y i := fun i hi => not_not.mp (Nat.find_min ex hi)
  have hgap := S.gap_after hg n x y hn (Nat.find_spec ex)
  rw [Real.dist_eq]
  refine (Real.abs_ofDigits_sub_ofDigits_le hn).trans ?_
  have h' : (S.N^n)⁻¹ ≤ g⁻¹ * dist (S.code x) (S.code y) := by
    rw [← mul_div_cancel_left₀ (S.N^n)⁻¹ hg.1.ne', inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by rw [mul_comm]; exact hgap) hg.1.le
  have u := S.pos
  calc
    ((m:ℝ)^n)⁻¹ = ((S.N^n)⁻¹) ^ a := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul u.le,
        mul_comm (n:ℝ), Real.rpow_mul_natCast u.le, hm]
    _ ≤ (g⁻¹ * dist (S.code x) (S.code y)) ^ a :=
      Real.rpow_le_rpow (by positivity) h' ha.le
    _ = _ := Real.mul_rpow (inv_nonneg.mpr hg.1.le) dist_nonneg

lemma holder_reading (hg : S.Spaced g) {a : ℝ≥0} (ha : 0 < a)
    (hm : S.N ^ (a:ℝ) = m) (hM : 1 < m) :
    ∃ (f : ℂ → ℝ) (B : ℝ≥0), HolderOnWith B a f S.attractor ∧
      Icc (0:ℝ) 1 ⊆ f '' S.attractor := by
  letI : NeZero m := ⟨by omega⟩
  let f : ℂ → ℝ := Real.ofDigits ∘ Function.invFun S.code
  have read (x : ℕ → Fin m) : f (S.code x) = Real.ofDigits x :=
    congrArg Real.ofDigits (Function.leftInverse_invFun (S.code_injective hg) x)
  let B : ℝ≥0 := ⟨g⁻¹ ^ (a:ℝ), Real.rpow_nonneg (inv_nonneg.mpr hg.1.le) _⟩
  have hH : HolderOnWith B a f S.attractor := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [read,read,edist_dist,edist_dist, ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist (S.code x) (S.code y)) (show 0 ≤ (a : ℝ) from a.property),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (show (0:ℝ) ≤ B from B.property)]
    exact ENNReal.ofReal_le_ofReal (S.reading_bound hg (show (0:ℝ)<a from ha) hm x y)
  have hsub : Icc (0:ℝ) 1 ⊆ f '' S.attractor := by
    intro z hz
    obtain ⟨x,_,hx⟩ := Real.ofDigits_SurjOn hM hz
    exact ⟨S.code x,mem_range_self x,(read x).trans hx⟩
  exact ⟨f,B,hH,hsub⟩

/-- The similarity exponent is a lower bound, without appealing to an
external similarity-dimension formula. -/
theorem dimension_lower (hg : S.Spaced g) {a : ℝ≥0} (ha : 0 < a)
    (hm : S.N ^ (a:ℝ) = m) (hM : 1 < m) : (a : ℝ≥0∞) ≤ dimH S.attractor := by
  obtain ⟨f,B,hH,hsub⟩ := S.holder_reading hg ha hm hM
  have hI : dimH (Icc (0:ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior, Module.finrank_self, Nat.cast_one]
    rw [interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  have h1 := (dimH_mono hsub).trans (hH.dimH_image_le ha)
  rw [hI] at h1
  by_contra! hf
  exact (not_lt_of_ge h1) ((ENNReal.div_lt_iff
    (Or.inl (ENNReal.coe_ne_zero.mpr ha.ne')) (Or.inl ENNReal.coe_ne_top)).mpr
    (by simpa using hf))

theorem gt_one (hg : S.Spaced g) (h : S.N < m) : 1 < dimH S.attractor := by
  have l := Real.log_pos S.hN
  have hm : (1:ℝ) < m := S.hN.trans h
  have ha : 1 < Real.log (m:ℝ) / Real.log S.N :=
    (one_lt_div l).mpr (Real.log_lt_log S.pos h)
  let a : ℝ≥0 := ⟨Real.log m / Real.log S.N, by linarith⟩
  have hl : 1 < a := ha
  have he : S.N ^ (a:ℝ) = m := by
    rw [Real.rpow_def_of_pos S.pos]
    change Real.exp (Real.log S.N * (Real.log m / Real.log S.N)) = _
    rw [mul_div_cancel₀ _ l.ne', Real.exp_log (zero_lt_one.trans hm)]
  have hk : 1 < m := by exact_mod_cast hm
  exact lt_of_lt_of_le (by exact_mod_cast hl : (1:ℝ≥0∞) < a)
    (S.dimension_lower hg (zero_lt_one.trans hl) he hk)

end GaussianPins.System
