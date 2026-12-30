module

public import PricePlane.Cost

/-!
# The moving controls

Only controls change their vertical coordinate. At a programming step
the two large exterior moves are exactly collinear, with no detour even
when the target station is off the initial horizontal axis.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane
open Real

abbrev Point := ℝ × ℝ

def length (x y : Point) := √((y.1-x.1)^2 + (y.2-x.2)^2)

def west (A r y : ℝ) : Point := (-r*A,y)
def east (A r y : ℝ) : Point := (r*A,y)

theorem span_length {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (y : ℝ) :
    length (west A r y) (east A r y) = 2 * r * A := by
  simp only [length,west,east,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,
    sqrt_sq_eq_abs,neg_mul,sub_neg_eq_add]
  rw [abs_of_nonneg (by positivity)]
  ring

theorem on_line {A r : ℝ} (x : Point) (hx : |x.1| ≤ r*A) :
    length (west A r x.2) x + length x (east A r x.2) = 2 * r * A := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  simp only [length,west,east,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,
    sqrt_sq_eq_abs,neg_mul,sub_neg_eq_add]
  rw [abs_of_nonneg (by linarith : 0 ≤ x.1 + r*A),abs_of_nonneg (by linarith : 0 ≤ r*A-x.1)]
  ring

theorem radial {a : ℝ} (ha : 0 < a) (y : ℝ) :
    √(a^2+y^2) ≤ a + y^2/(2*a) := by
  have hx : a ≤ √(a^2+y^2) := by
    exact (sqrt_sq ha.le).symm.le.trans (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y)))
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  calc
    _ ≤ (√(a^2+y^2)-a) * (√(a^2+y^2)+a) :=
       mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hx)
    _ = _ := by nlinarith [sq_sqrt (show 0 ≤ a^2+y^2 by positivity)]

/-- Moving the control from one line to the next. -/
theorem step_distance {A : ℝ} (hA : 0 < A) (r y z : ℝ) :
    length (west A r y) (west A (r+1) z) + length (east A r y) (east A (r+1) z)
       ≤ 2*A + (z-y)^2/A := by
  simp only [length,west,east,show (-(r+1)*A - -r*A)^2 = A^2 by ring,
    show ((r+1)*A - r*A)^2 = A^2 by ring]
  exact (add_le_add (radial hA (z-y)) (radial hA (z-y))).trans_eq (by ring)

/-- Moving a pair of copies from a record site to the initial endpoints. -/
theorem start_distance {A : ℝ} (hA : 0 < A) (x : Point) (hx : |x.1| ≤ A/2) :
    length x (west A 1 0) + length x (east A 1 0) ≤ 2*A + 2*x.2^2/A := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have half (b : ℝ) (hb : A/2 ≤ b) : √(b^2+x.2^2) ≤ b + x.2^2/A :=
    (radial (by linarith : 0 < b) x.2).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) hA (by linarith)))
  simp only [length,west,east,one_mul,neg_one_mul,zero_sub,neg_sq,
    show (-A-x.1)^2 = (A+x.1)^2 by ring]
  exact (add_le_add (half (A+x.1) (by linarith))
    (half (A-x.1) (by linarith))).trans_eq (by ring)

end PhasePrices.Plane
