import CutOverlaps.WordDerivative
import Mathlib.Analysis.Calculus.DSlope

/-! An exponential relative error composes additively, even for
complex derivative and secant factors. Both directions are kept. -/

noncomputable section
namespace CutOverlaps.Distortion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {a b c d : 𝕜} {t u C s : ℝ}

def Relative (a b : 𝕜) (t : ℝ) := ‖a-b‖ ≤ (Real.exp t-1)*‖b‖

structure Pair (a b : 𝕜) (t : ℝ) : Prop where
  forward : Relative a b t
  reverse : Relative b a t

theorem Relative.growth (h : Relative a b t) : ‖a‖ ≤ Real.exp t * ‖b‖ := by
  unfold Relative at h
  linarith only [h,norm_le_norm_sub_add a b]

theorem Relative.mul (h : Relative a b t) (k : Relative c d u) : Relative (a*c) (b*d) (t+u) := by
  have eq : a*c - b*d = a*(c-d)+(a-b)*d := by ring
  unfold Relative
  rw [eq,Real.exp_add,norm_mul b d]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have g := mul_le_mul h.growth k (norm_nonneg (c-d))
    (mul_nonneg (Real.exp_pos t).le (norm_nonneg b))
  have f := mul_le_mul_of_nonneg_right (show ‖a-b‖ ≤ _ from h) (norm_nonneg d)
  exact (add_le_add g f).trans_eq (by ring)

theorem Relative.mono (h : Relative a b t) (le : t ≤ u) : Relative a b u :=
  le_trans h (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (Real.exp_le_exp.mpr le) 1) (norm_nonneg _))

theorem Relative.of_dist (pos : 0 ≤ C) (nn : 0 ≤ s)
    (bound : ‖a-b‖ ≤ C*s) (lower : 1 ≤ C*‖b‖) : Relative a b (C^2*s) := by
  have le : C^2*s ≤ Real.exp (C^2*s)-1 := by
    linarith only [Real.add_one_le_exp (C^2*s)]
  refine bound.trans (le_trans ?_ (mul_le_mul_of_nonneg_right le (norm_nonneg _)))
  linarith only [mul_le_mul_of_nonneg_left lower (mul_nonneg pos nn)]

theorem Pair.of_dist (pos : 0 ≤ C) (nn : 0 ≤ s) (bound : ‖a-b‖ ≤ C*s)
    (ha : 1 ≤ C*‖a‖) (hb : 1 ≤ C*‖b‖) : Pair a b (C^2*s) := by
  rw [norm_sub_rev] at bound
  exact ⟨Relative.of_dist pos nn (by rwa [norm_sub_rev]) hb,
    Relative.of_dist pos nn bound ha⟩

theorem Pair.mul (h : Pair a b t) (k : Pair c d u) : Pair (a*c) (b*d) (t+u) :=
  ⟨h.forward.mul k.forward,h.reverse.mul k.reverse⟩

theorem Pair.mono (h : Pair a b t) (le : t ≤ u) : Pair a b u :=
  ⟨h.forward.mono le,h.reverse.mono le⟩

theorem Pair.same (a : 𝕜) (nn : 0 ≤ t) : Pair a a t := by
  have h : Pair a a 0 := by constructor <;> simp [Relative]
  exact h.mono nn

theorem Relative.linear (h : Relative a b t) (pos : 0 ≤ t) (bound : t ≤ u) :
    ‖a-b‖ ≤ Real.exp u * t * ‖b‖ := by
  have le := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at le
  refine le_trans h (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact le_trans (by linarith only [le] : Real.exp t - 1 ≤ Real.exp t * t)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr bound) pos)

end CutOverlaps.Distortion
