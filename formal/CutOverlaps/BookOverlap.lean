import CutOverlaps.BookGauge

/-! A directed comparison using only the mask of the
first law. The two tails need not be simultaneously
controlled. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary
variable {t x y : ℝ}

theorem geometric (pos : 0 < t) (a : 0 ≤ x) (b : 0 ≤ y) :
    Real.sqrt (x*y) ≤ t*x + y/t := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have eq : t*x*(y/t) = x*y := by field_simp
  nlinarith only [sq_nonneg (t*x-y/t),eq,mul_nonneg a b]

theorem directed (P : Prop) [Decidable P] (pos : 0 < t) (a : 0 ≤ x) (b : 0 ≤ y) :
    Real.sqrt (x*y) ≤ t*x + t*y +
      ((if P then 0 else x) + (if P then y else 0))/t := by
  by_cases h : P
  · rw [if_pos h,if_pos h,zero_add]
    exact (geometric pos a b).trans (add_le_add (le_add_of_nonneg_right
      (mul_nonneg pos.le b)) le_rfl)
  rw [if_neg h,if_neg h,add_zero,mul_comm x y]
  exact (geometric pos b a).trans (add_le_add (le_add_of_nonneg_left
    (mul_nonneg pos.le a)) le_rfl)

namespace Gauge

variable {E : Type*} [AddCommMonoid E] (g : Gauge E) {p r : Law E}

theorem overlap_bound (a : g.valid p) (b : g.valid r) (A : Finset ℤ)
    (pos : 0 < t) :
    overlap g.d p r ≤ t*(g.K*p.information) + t*(g.K*r.information)
      + (g.tail p A + g.spend r A)/t := by
  refine Real.tsum_le_of_sum_le (fun _ => Real.sqrt_nonneg _) ?_
  intro T
  refine (sum_le_sum fun h _ => directed (h ∈ A) pos (g.nn _ a h) (g.nn _ b h)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←sum_div,sum_add_distrib]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (g.mass p a T) pos.le)
    (mul_le_mul_of_nonneg_left (g.mass r b T) pos.le))
    (div_le_div_of_nonneg_right (add_le_add (g.outside a A T) (g.inside b A T)) pos.le)

theorem small {W n : ℝ} (a : g.valid p) (b : g.valid r) (A : Finset ℤ)
    (pos : 0 < t) (left : g.K*p.information ≤ W*n)
    (right : g.K*r.information ≤ W*n) (tail : g.tail p A ≤ t^2*W*n)
    (cross : g.spend r A ≤ t^2*W*n) :
    overlap g.d p r ≤ 4*t*W*n := by
  refine (g.overlap_bound a b A pos).trans ?_
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left left pos.le)
    (mul_le_mul_of_nonneg_left right pos.le))
    (div_le_div_of_nonneg_right (add_le_add tail cross) pos.le)).trans_eq ?_
  field_simp
  ring

end Gauge
end CutOverlaps.Dictionary
