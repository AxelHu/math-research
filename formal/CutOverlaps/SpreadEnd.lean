import CutOverlaps.SpreadDyadic

/-! Eventually every cell has zero diameter on a fixed
finite support, even if the ambient distance is only a
pseudometric. The point mass need not equal a cell mass. -/

noncomputable section
open Finset Filter
namespace CutOverlaps.Dictionary.Dyadic

variable {E L : Type*} [PseudoMetricSpace E] (a : Dyadic E L)
    (p : Law E) (i : Fin p.size)

theorem isolate (x y : E) :
    ∀ᶠ n : ℕ in atTop, a.cell n x = a.cell n y → dist x y = 0 := by
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with eq|pos
  · exact Eventually.of_forall fun _ _ => eq.symm
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_gt_atTop (a.D/dist x y))] with n h
  intro same
  exact ((a.small n x y same).not_gt ((div_lt_iff₀ pos).mp h)).elim

theorem vanish : ∀ᶠ n : ℕ in atTop, a.charge p i n = 0 := by
  have same : ∀ᶠ n : ℕ in atTop, ∀ j : Fin p.size, a.cell n (p.value i) = a.cell n (p.value j) →
      dist (p.value i) (p.value j) = 0 :=
    eventually_all.mpr fun j => a.isolate (p.value i) (p.value j)
  filter_upwards [same] with n hn
  unfold charge Cell.moment Cell.average
  suffices ∑ j, Cell.part p (a.cell n) (p.value i) j * dist (p.value i) (p.value j) = 0 by
    rw [this,zero_div,mul_zero]
  refine sum_eq_zero fun j _ => ?_
  by_cases eq : a.cell n (p.value j) = a.cell n (p.value i)
  · rw [hn _ eq.symm,mul_zero]
  rw [Cell.part,if_neg eq,zero_mul]

theorem pointwise (T : Finset ℕ) :
    ∑ k ∈ T, a.charge p i k ≤ 2*a.D*bits (p.fiber i) := by
  obtain ⟨n,high,eq⟩ := ((eventually_gt_atTop (T.sup id)).and (a.vanish p i)).exists
  have small : T ⊆ range n :=
    fun _ h => mem_range.mpr ((Finset.le_sup (f := id) h).trans_lt high)
  have bill := a.path p i n
  rw [eq,zero_add] at bill
  exact (sum_le_sum_of_subset_of_nonneg small (fun k _ _ => a.positive p i k)).trans
    (bill.trans (mul_le_mul_of_nonneg_left (Angles.bits_mono (p.fiber_positive i)
      (Cell.live p _ _)) (mul_nonneg (by norm_num) a.nn)))

end CutOverlaps.Dictionary.Dyadic
