import SharpRemainder.Correction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Convexity of the logarithmic tail via the mean value theorem.
Retaining degree five gives a quantitative strict bound. -/

noncomputable section
namespace SharpRemainder.LogTail

def poly (x : ℝ) := x + x^2/2 + x^3/3 + x^4/4
def slope4 (x : ℝ) := 1+x+x^2+x^3
def tail (x : ℝ) := -Real.log (1-x) - poly x - x^5/5
def rate (x : ℝ) := x^5/(1-x)

theorem at_zero : tail 0 = 0 := by norm_num [tail,poly]

theorem derivative {x : ℝ} (hx : x < 1) : HasDerivAt tail (rate x) x := by
  have hi := hasDerivAt_id' x
  have hn := (sub_pos.mpr hx).ne'
  have hp := ((hi.add ((hi.pow 2).div_const 2)).add
    ((hi.pow 3).div_const 3)).add ((hi.pow 4).div_const 4)
  have h := ((((hi.const_sub 1).log hn).neg).sub hp).sub ((hi.pow 5).div_const 5)
  convert h using 1
  unfold rate
  norm_num
  field_simp
  ring

theorem rate_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    rate x ≤ rate y := by
  exact div_le_div₀ (pow_nonneg (hx.trans hxy) 5)
    (pow_le_pow_left₀ hx hxy 5) (by linarith) (by linarith)

theorem mvt {x y : ℝ} (hxy : x < y) (hy : y < 1) :
    ∃ c, x < c ∧ c < y ∧ tail y-tail x = rate c*(y-x) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope tail rate hxy
    (fun t ht => (derivative (ht.2.trans_lt hy)).continuousAt.continuousWithinAt)
    (fun t ht => derivative (ht.2.trans hy))
  exact ⟨c,hc.1,hc.2,((eq_div_iff (sub_pos.mpr hxy).ne').mp he).symm⟩

theorem end_bound {b : ℝ} (hb : 0 < b) (hl : b < 1) : tail b ≤ rate b*b := by
  obtain ⟨c,hc,hu,he⟩ := mvt hb hl
  rw [at_zero,sub_zero,sub_zero] at he
  exact he.le.trans (mul_le_mul_of_nonneg_right (rate_mono hc.le hu.le hl) hb.le)

theorem chord {x b : ℝ} (hx : 0 ≤ x) (hu : x ≤ b) (hl : b < 1) :
    b*tail x ≤ x*tail b := by
  rcases hx.eq_or_lt with rfl|hp
  · simp [at_zero]
  rcases hu.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨c,hc,hc',he⟩ := mvt hp (h.trans hl)
  obtain ⟨d,hxd,hd,hf⟩ := mvt h hl
  rw [at_zero,sub_zero,sub_zero] at he
  have hcd := rate_mono hc.le (hc'.trans hxd).le (hd.trans hl)
  linarith [mul_le_mul_of_nonneg_right hcd (mul_nonneg hp.le (sub_nonneg.mpr h.le)),
    congrArg (fun v : ℝ => (b-x)*v) he, congrArg (fun v : ℝ => x*v) hf]

end SharpRemainder.LogTail
