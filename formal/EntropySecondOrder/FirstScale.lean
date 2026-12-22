import EntropySecondOrder.FirstEntry

/-!
# A second inequality for the same cost

The reciprocal occupation estimate yields a bound at every parameter,
which allows the two differential estimates to be combined before
integrating and before taking any limits.
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Filter Set

namespace EntropySecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
open scoped Topology
namespace Flow

variable {P : Frame E} (U : Flow P)

theorem small_mass (h : U.Ends) : 1 - exp (-U.mass) ≤ 2 * U.B := by
  by_cases hd : 0 < U.delta
  · obtain ⟨r,hr⟩ := U.minimum h
    have hx := (h.pos r)
    have hl := Real.log_le_sub_one_of_pos (div_pos hd hx)
    rw [Real.log_div hd.ne' hx.ne'] at hl
    have hh : Real.log U.delta ≤ -U.mass := by linarith only [hl,U.min_cost h hr]
    have hv := (Real.log_le_iff_le_exp hd).mp hh
    unfold delta at hv
    linarith only [hv]
  · unfold delta at hd
    linarith only [not_lt.mp hd,exp_pos (-U.mass)]

theorem two_scales [FiniteDimensional ℝ E] (h : U.Ends) (ha : U.Averaged) :
    max (1-exp (-U.mass)) (1-63*exp (-2*U.mass)) ≤ 2*U.B :=
  max_le (U.small_mass h) (U.first_entry h ha).le

end Flow
end EntropySecondOrder
