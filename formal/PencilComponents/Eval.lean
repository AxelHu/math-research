import PencilComponents.Relations

/-! The multiplication table forced by the seven normalized relations. -/
namespace PencilComponents.Cubic.Relations

open Model

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
variable (a b c d : R)

def eval (v : Model K) : R :=
  let x := algebraMap K R ∘ coord v
  x 0 + x 1 * a + x 2 * b + x 3 * c + x 4 * d +
    x 5 * (a*c) + x 6 * (a*d) + x 7 * (b*d)

variable {a b c d} (h : Relations a b c d)
include h

theorem mult_a (v : Model K) :
    eval a b c d v * a =
      algebraMap K R (coord v 0) * a + algebraMap K R (coord v 3) * (a*c) +
        algebraMap K R (coord v 4) * (a*d) := by
  simp only [eval, Function.comp_apply]
  linear_combination
    algebraMap K R (coord v 1) * h.aa + algebraMap K R (coord v 2) * h.ab +
    algebraMap K R (coord v 5) * h.ac_zero.1 +
    algebraMap K R (coord v 6) * h.ad_zero.1 +
    algebraMap K R (coord v 7) * h.bd_zero.1

theorem mult_b (v : Model K) :
    eval a b c d v * b =
      algebraMap K R (coord v 0) * b - 2 * algebraMap K R (coord v 2) * (a*c) -
        algebraMap K R (coord v 3) * (a*d) + algebraMap K R (coord v 4) * (b*d) := by
  simp only [eval, Function.comp_apply]
  linear_combination
    algebraMap K R (coord v 1) * h.ab + algebraMap K R (coord v 2) * h.bb +
    algebraMap K R (coord v 3) * h.bc + algebraMap K R (coord v 5) * h.ac_zero.2.1 +
    algebraMap K R (coord v 6) * h.ad_zero.2.1 +
    algebraMap K R (coord v 7) * h.bd_zero.2.1

theorem mult_c (v : Model K) :
    eval a b c d v * c =
      algebraMap K R (coord v 0) * c + algebraMap K R (coord v 1) * (a*c) -
        algebraMap K R (coord v 2) * (a*d) - 2 * algebraMap K R (coord v 3) * (b*d) := by
  simp only [eval, Function.comp_apply]
  linear_combination
    algebraMap K R (coord v 2) * h.bc + algebraMap K R (coord v 3) * h.cc +
    algebraMap K R (coord v 4) * h.cd + algebraMap K R (coord v 5) * h.ac_zero.2.2.1 +
    algebraMap K R (coord v 6) * h.ad_zero.2.2.1 +
    algebraMap K R (coord v 7) * h.bd_zero.2.2.1

theorem mult_d (v : Model K) :
    eval a b c d v * d =
      algebraMap K R (coord v 0) * d + algebraMap K R (coord v 1) * (a*d) +
        algebraMap K R (coord v 2) * (b*d) := by
  simp only [eval, Function.comp_apply]
  linear_combination
    algebraMap K R (coord v 3) * h.cd + algebraMap K R (coord v 4) * h.dd +
    algebraMap K R (coord v 5) * h.ac_zero.2.2.2 +
    algebraMap K R (coord v 6) * h.ad_zero.2.2.2 +
    algebraMap K R (coord v 7) * h.bd_zero.2.2.2

theorem mult_ac (v : Model K) :
    eval a b c d v * (a*c) = algebraMap K R (coord v 0) * (a*c) := by
  rw [← mul_assoc, h.mult_a]
  linear_combination algebraMap K R (coord v 3) * h.ac_zero.2.2.1 +
    algebraMap K R (coord v 4) * h.ad_zero.2.2.1

theorem mult_ad (v : Model K) :
    eval a b c d v * (a*d) = algebraMap K R (coord v 0) * (a*d) := by
  rw [← mul_assoc, h.mult_a]
  linear_combination algebraMap K R (coord v 3) * h.ac_zero.2.2.2 +
    algebraMap K R (coord v 4) * h.ad_zero.2.2.2

theorem mult_bd (v : Model K) :
    eval a b c d v * (b*d) = algebraMap K R (coord v 0) * (b*d) := by
  rw [← mul_assoc, h.mult_b]
  linear_combination -2 * algebraMap K R (coord v 2) * h.ac_zero.2.2.2 -
    algebraMap K R (coord v 3) * h.ad_zero.2.2.2 +
    algebraMap K R (coord v 4) * h.bd_zero.2.2.2

end PencilComponents.Cubic.Relations
