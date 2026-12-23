import CutOverlaps.HistoryJetBound
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! Arbitrary one-sided or two-sided Taylor estimates for a real
analytic function. The interval can have either orientation and
the constants are uniform up to both endpoints. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}
variable {a : ℝ}

def taylor (f : ℝ → ℝ) (a : ℝ) (k : ℕ) (x : ℝ) :=
  ∑ j : Fin (k+1), (iteratedDeriv j f a / j.val.factorial) * (x-a)^j.val

theorem taylor_eq (f : ℝ → ℝ) (a : ℝ) (k : ℕ) :
    taylor f a k = taylorWithinEval f k univ a := by
  funext x
  rw [taylor,taylor_within_apply,Fin.sum_univ_eq_sum_range
    (fun j => (iteratedDeriv j f a / j.factorial) * (x-a)^j)]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [iteratedDerivWithin_univ,smul_eq_mul]
  ring

theorem taylor_center (f : ℝ → ℝ) (a : ℝ) (k : ℕ) : taylor f a k a = f a := by
  rw [taylor_eq,taylorWithinEval_self]

theorem taylor_diff (f : ℝ → ℝ) (a x : ℝ) (k : ℕ) :
    HasDerivAt (taylor f a (k+1)) (taylor (deriv f) a k x) x := by
  rw [taylor_eq,taylor_eq,←derivWithin_univ (f := f)]
  exact hasDerivAt_taylorWithinEval_succ f k

theorem taylor_error (n : ℕ)
    (hf : AnalyticOnNhd ℝ f (uIcc a x))
    (bd : ∀ t ∈ uIcc a x, |iteratedDeriv (n+1) f t| ≤ M) :
    |f x - taylor f a n x| ≤ M * |x-a|^(n+1) := by
  have nn : 0 ≤ M := (abs_nonneg _).trans (bd a left_mem_uIcc)
  induction n generalizing f x with
  | zero =>
    rw [taylor_eq,taylor_within_zero_eval,pow_one,←Real.norm_eq_abs,←Real.norm_eq_abs]
    exact (convex_uIcc a x).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hf _ ht).differentiableAt)
      (fun t ht => by simpa only [zero_add,iteratedDeriv_one,Real.norm_eq_abs] using bd t ht)
      left_mem_uIcc right_mem_uIcc
  | succ n ih =>
    let R (z : ℝ) := f z - taylor f a (n+1) z
    have d (t : ℝ) (ht : t ∈ uIcc a x) :
        HasDerivAt R (deriv f t - taylor (deriv f) a n t) t :=
      (hf _ ht).differentiableAt.hasDerivAt.sub (taylor_diff _ _ _ _)
    have est (t : ℝ) (ht : t ∈ uIcc a x) : ‖deriv R t‖ ≤ M * |x-a|^(n+1) := by
      rw [(d _ ht).deriv,Real.norm_eq_abs]
      have sub := uIcc_subset_uIcc_left ht
      refine (ih (x := t) (fun u hu => (hf _ (sub hu)).deriv) ?_).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_left_of_mem_uIcc ht) _) nn)
      intro u hu
      rw [←iteratedDeriv_succ']
      exact bd _ (sub hu)
    have e := (convex_uIcc a x).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (d _ ht).differentiableAt) est left_mem_uIcc right_mem_uIcc
    simp only [R,taylor_center,sub_self,sub_zero,Real.norm_eq_abs] at e
    rw [pow_succ _ (n+1),←mul_assoc]
    exact e

theorem derivative_error (n : ℕ)
    (hf : AnalyticOnNhd ℝ f (uIcc a x))
    (bd : ∀ t ∈ uIcc a x, |iteratedDeriv (n+2) f t| ≤ M) :
    |deriv f x - deriv (taylor f a (n+1)) x| ≤ M * |x-a|^(n+1) := by
  rw [(taylor_diff _ _ _ _).deriv]
  apply taylor_error n (fun t ht => (hf _ ht).deriv)
  intro t ht
  rw [←iteratedDeriv_succ']
  exact bd t ht

end CutOverlaps.History.Jet
