import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Tail bounds for the derivative and its logarithmic derivative. -/

noncomputable section
namespace SidonSextics

structure Coeff where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Coeff
variable (f : Coeff)

def val (x : ℝ) := x^6 + f.a*x^3 + f.b*x^2 + f.c*x
def D (x : ℝ) := 6*x^5 + (3*f.a)*x^2 + (2*f.b)*x + f.c
def E (x : ℝ) := 30*x^4 + (6*f.a)*x + 2*f.b
def F (x : ℝ) := 120*x^3 + 6*f.a
def G (x : ℝ) := f.E x / f.D x
def G' (x : ℝ) := (f.F x * f.D x - f.E x * f.E x) / (f.D x)^2

theorem diff_val (x : ℝ) : HasDerivAt f.val (f.D x) x := by
  unfold val D
  have h := hasDerivAt_id' x
  convert ((((h.pow 6).add ((h.pow 3).const_mul f.a)).add
    ((h.pow 2).const_mul f.b)).add (h.const_mul f.c)) using 1
  norm_num
  ring

theorem diff_D (x : ℝ) : HasDerivAt f.D (f.E x) x := by
  unfold D E
  have h := hasDerivAt_id' x
  convert (((((h.pow 5).const_mul 6).add ((h.pow 2).const_mul (3*f.a))).add
    (h.const_mul (2*f.b))).add_const f.c) using 1
  norm_num
  ring

theorem diff_E (x : ℝ) : HasDerivAt f.E (f.F x) x := by
  unfold E F
  have h := hasDerivAt_id' x
  convert ((((h.pow 4).const_mul 30).add (h.const_mul (6*f.a))).add_const (2*f.b)) using 1
  norm_num
  ring

theorem diff_G {x : ℝ} (h : 0 < f.D x) : HasDerivAt f.G (f.G' x) x :=
  (f.diff_E x).div (f.diff_D x) h.ne'

def start := 1000 * (1 + |f.a| + |f.b| + |f.c|)

theorem start_one : 1 ≤ f.start := by
  unfold start
  linarith [abs_nonneg f.a, abs_nonneg f.b, abs_nonneg f.c]

private theorem scaled {x c : ℝ} (one : 1 ≤ x) (h : 1000 * |c| ≤ x)
    (n : ℕ) (hn : 1 ≤ n) : -(1/1000 : ℝ) ≤ c/x^n ∧ c/x^n ≤ 1/1000 := by
  have pos : 0 < x := lt_of_lt_of_le zero_lt_one one
  have hx : x ≤ x ^ n := by simpa using pow_le_pow_right₀ one hn
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith [le_abs_self c, neg_le_abs c]

private theorem scalar (u v w : ℝ)
    (h₁ : -(1/1000) ≤ u ∧ u ≤ 1/1000) (h₂ : -(1/1000) ≤ v ∧ v ≤ 1/1000)
    (h₃ : -(1/1000) ≤ w ∧ w ≤ 1/1000) :
    let d := 6+3*u+2*v+w
    let e := 30+6*u+2*v
    let b := 120+6*u
    5 ≤ d ∧ d ≤ 7 ∧ b*d - e*e ≤ -2*(d*d) := by
  let d := 6+3*u+2*v+w
  let e := 30+6*u+2*v
  let b := 120+6*u
  have tu : 5 ≤ d ∧ d ≤ 61/10 := by unfold d; constructor <;> linarith
  have te : 29 ≤ e := by unfold e; linarith
  have tb : b ≤ 121 := by unfold b; linarith
  have h0 : 0 ≤ d := by linarith
  have q₁ := mul_le_mul tb tu.2 h0 (by norm_num)
  have q₂ := mul_le_mul te te (by norm_num) (by linarith)
  have q₃ := mul_le_mul tu.2 tu.2 h0 (by norm_num)
  exact ⟨tu.1, by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
theorem bounds {x : ℝ} (hx : f.start ≤ x) :
    5*x^5 ≤ f.D x ∧ f.D x ≤ 7*x^5 ∧ f.G' x ≤ -2/x^2 := by
  have one := f.start_one.trans hx
  have pos := lt_of_lt_of_le zero_lt_one one
  have ha : 1000 * |f.a| ≤ x := by
    unfold start at hx; linarith [abs_nonneg f.b, abs_nonneg f.c]
  have hb : 1000 * |f.b| ≤ x := by
    unfold start at hx; linarith [abs_nonneg f.a, abs_nonneg f.c]
  have hc : 1000 * |f.c| ≤ x := by
    unfold start at hx; linarith [abs_nonneg f.a, abs_nonneg f.b]
  obtain ⟨lo,hi,ineq⟩ := scalar _ _ _ (scaled one ha 3 (by decide))
    (scaled one hb 4 (by decide)) (scaled one hc 5 (by decide))
  have aux : 5*x^5 ≤ f.D x ∧ f.D x ≤ 7*x^5 := by
    unfold D
    field_simp at lo hi
    constructor <;> linarith
  refine ⟨aux.1,aux.2,?_⟩
  have hp : 0 < f.D x := lt_of_lt_of_le (by positivity) aux.1
  unfold G'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold F D E
  field_simp at ineq
  linarith

theorem D_pos {x : ℝ} (hx : f.start ≤ x) : 0 < f.D x := by
  have h := lt_of_lt_of_le zero_lt_one (f.start_one.trans hx)
  exact lt_of_lt_of_le (by positivity) (f.bounds hx).1

end Coeff
end SidonSextics
