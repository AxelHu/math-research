import QuarterSlices.Certificate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the integer inequalities to angular and logarithmic bounds. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace QuarterSlices

open Set Real

def Point.val (a : Point) : ℝ := (a.num : ℝ) / a.den

theorem Point.bounds {a : Point} (h : a.valid) :
    0 < (a.den : ℝ) ∧ -1 ≤ a.val ∧ a.val ≤ 1 := by
  obtain ⟨p, lo, hi⟩ := of_decide_eq_true h
  have d : 0 < (a.den : ℝ) := by exact_mod_cast p
  refine ⟨d, (le_div_iff₀ d).mpr ?_, (div_le_iff₀ d).mpr ?_⟩
  · rw [neg_one_mul]
    exact_mod_cast lo
  · rw [one_mul]
    exact_mod_cast hi

theorem price_sound {m : ℕ} (h : priceCheck m) :
    0 < m ∧ m ≤ 13 ∧
    1000000000 * Real.log (m:ℝ) ≤ (price m).units * Real.log 125 := by
  obtain ⟨a,b,c,u,v⟩ := of_decide_eq_true h
  have pos : 0 < (m : ℝ) := by exact_mod_cast a
  have q : 0 < ((price m).q : ℝ) := by exact_mod_cast c
  have l : 0 ≤ Real.log 125 := Real.log_nonneg (by norm_num)
  have x : (m:ℝ)^(price m).q ≤ (125:ℝ)^(price m).p := by exact_mod_cast u
  have y : (1000000000:ℝ) * (price m).p ≤ ((price m).units:ℝ) * (price m).q := by
    exact_mod_cast v
  have e := Real.log_le_log (pow_pos pos _) x
  rw [Real.log_pow, Real.log_pow] at e
  refine ⟨a,b, (mul_le_mul_iff_right₀ q).mp ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right y l, e]

private theorem increasing_gap {f : ℝ → ℝ} (h : f 0 = 0) (d : ℝ → ℝ)
    (e : ∀ x, HasDerivAt f (d x) x) (p : ∀ x, 0 ≤ d x) (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ f z := by
  have m : MonotoneOn f univ :=
    monotoneOn_of_hasDerivWithinAt_nonneg convex_univ
      (continuous_iff_continuousAt.mpr fun x => (e x).continuousAt).continuousOn
      (fun x _ => (e x).hasDerivWithinAt) (fun x _ => p x)
  exact h.symm.trans_le (m (mem_univ _) (mem_univ _) hz)

theorem atan_low {z : ℝ} (p : 0 ≤ z) : z-z^3/3 ≤ Real.arctan z := by
  let f := fun x : ℝ => Real.arctan x - (x - x^3/3)
  have d (x : ℝ) : HasDerivAt f (x^4/(1+x^2)) x := by
    have h := (Real.hasDerivAt_arctan x).sub
      ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 3))
    convert h using 1
    field_simp
    ring
  exact sub_nonneg.mp (increasing_gap (f := f) (by simp [f]) _ d
    (fun x => by positivity) z p)

theorem atan_high {z : ℝ} (p : 0 ≤ z) : Real.arctan z ≤ z-z^3/3+z^5/5 := by
  let f := fun x : ℝ => x - x^3/3 + x^5/5 - Real.arctan x
  have d (x : ℝ) : HasDerivAt f (x^6/(1+x^2)) x := by
    have h := (((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 3)).add
      (((hasDerivAt_id' x).pow 5).div_const 5)).sub (Real.hasDerivAt_arctan x)
    convert h using 1
    field_simp
    ring
  exact sub_nonneg.mp (increasing_gap (f := f) (by simp [f]) _ d
    (fun x => by positivity) z p)

def angle (a b : Point) := Real.arctan b.val - Real.arctan a.val

theorem angle_formula {a b : Point} (ha : a.valid) (hb : b.valid)
    (px : 0 < cross a b) (py : 0 < inner a b) :
    a.val < b.val ∧ angle a b = Real.arctan ((cross a b : ℝ) / inner a b) := by
  have da := (Point.bounds ha).1
  have db := (Point.bounds hb).1
  have x : 0 < (b.num:ℝ)*a.den-a.num*(b.den:ℝ) := by exact_mod_cast px
  have y : 0 < (b.den:ℝ)*a.den+a.num*(b.num:ℝ) := by exact_mod_cast py
  have branch : b.val * -a.val < 1 := by
    unfold Point.val
    field_simp
    linarith
  refine ⟨(div_lt_div_iff₀ da db).mpr (by linarith), ?_⟩
  rw [angle, sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add branch]
  congr 1
  unfold Point.val cross inner
  push_cast
  field_simp
  ring

theorem angle_sound {a b : Point} {u v : ℤ}
    (ha : a.valid) (hb : b.valid) (h : angleCheck a b u v) :
    a.val < b.val ∧ 0 < u ∧ (u:ℝ) ≤ 10000000000 * angle a b ∧
      10000000000 * angle a b ≤ (v:ℝ) := by
  obtain ⟨px,py,pu,_,lo,hi⟩ := of_decide_eq_true h
  obtain ⟨ordered, formula⟩ := angle_formula ha hb px py
  let X := (cross a b : ℝ)
  let Y := (inner a b : ℝ)
  have xp : 0 < X := by unfold X; exact_mod_cast px
  have yp : 0 < Y := by unfold Y; exact_mod_cast py
  have hp : 0 ≤ X / Y := by positivity
  have low : 3*(u:ℝ)*Y^3 ≤ 10000000000 * (3*X*Y^2 - X^3) := by unfold X Y; exact_mod_cast lo
  have high : 10000000000 * (15*X*Y^4 - 5*X^3*Y^2 + 3*X^5) ≤ 15*(v:ℝ)*Y^5 := by
    unfold X Y
    exact_mod_cast hi
  rw [formula]
  refine ⟨ordered,pu,le_trans ?_ (mul_le_mul_of_nonneg_left (atan_low hp) (by norm_num)),
    le_trans (mul_le_mul_of_nonneg_left (atan_high hp) (by norm_num)) ?_⟩
  · field_simp
    linarith only [low]
  · field_simp
    linarith only [high]

end QuarterSlices
