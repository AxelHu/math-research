import CutOverlaps.SplitGrids

/-! The comparison survives removal of an arbitrary
finite mask, uniformly in the size of the observation. -/

noncomputable section
open Finset Filter Topology
namespace CutOverlaps.Dictionary
open Split

variable {E D G L : Type*} [AddCommMonoid E] [PseudoMetricSpace E] [Fintype G]
    {g : Gauge E} {p : Law E}

omit [PseudoMetricSpace E] in
theorem Gauge.tail_limit (ok : g.valid p) (A : Finset ℤ) :
    Tendsto (fun T : Finset ℤ => ∑ h ∈ T, if h ∈ A then 0 else g.d p h)
      atTop (𝓝 (g.tail p A)) := by
  have nn (h) : 0 ≤ if h ∈ A then 0 else g.d p h := by
    split <;> [exact le_rfl;exact g.nn _ ok h]
  exact (summable_of_sum_le nn (g.outside ok A)).hasSum

theorem Grids.tail (a : Grids g G L) (σ : Fin p.size → D)
    (ok : g.valid p) (A : Finset ℤ) :
    ∑ t : Tags σ, mass p σ t * g.tail (child p σ t) A ≤ 2*g.tail p A := by
  have lim := tendsto_finset_sum univ (fun t _ =>
    (tendsto_const_nhds (x := mass p σ t)).mul (Gauge.tail_limit (a.valid σ ok t) A))
  refine le_of_tendsto lim (Eventually.of_forall ?_)
  intro T
  simp_rw [mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.outside ok A T)
    (show 0 ≤ (2:ℝ) by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  by_cases hy : h ∈ A
  · simp only [if_pos hy,mul_zero,sum_const_zero,le_refl]
  simp only [if_neg hy]
  exact a.level σ ok h

end CutOverlaps.Dictionary
