import ReturnEntropy.Grid
import Mathlib.MeasureTheory.Measure.Real

/-! A summable sequence of failed approximations gives a countable
conull set, and a bound on the entire exceptional mass at every tail. -/
noncomputable section
namespace ReturnEntropy

open MeasureTheory Filter
open scoped Topology ENNReal

def rationalPoints : Set UnitAddCircle :=
  Set.range fun z : ℤ × ℕ => (((z.1 : ℝ) / z.2 : ℝ) : UnitAddCircle)

theorem countable_rationalPoints : rationalPoints.Countable :=
  Set.countable_range _

def missed (k : ℕ → ℕ) (r : ℕ → ℝ) (j : ℕ) : Set UnitAddCircle :=
  {x | r j ≤ ‖k j • x‖}

theorem no_misses {x : UnitAddCircle} {k : ℕ → ℕ} {r : ℕ → ℝ} {N : ℕ}
    (hk : ∀ j, 0 < k j) (limit : Tendsto r atTop (𝓝 0))
    (spacing : ∀ j ≥ N, k (j+1) * r j + k j * r (j+1) ≤ 1)
    (good : ∀ j ≥ N, x ∉ missed k r j) :
    k N • x = 0 ∧ x ∈ rationalPoints := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective
    (s := AddSubgroup.zmultiples (1 : ℝ)) x
  have h := exact_grid (x := y) hk limit spacing
    (fun j hj => lt_of_not_ge (good j hj))
  have nonzero : (k N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hk N)).ne'
  refine ⟨?_, ⟨(round (k N * y), k N), ?_⟩⟩
  · change k N • (y : UnitAddCircle) = 0
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff]
    refine ⟨round (k N * y), ?_⟩
    rw [zsmul_eq_mul, mul_one]
    exact ((eq_div_iff nonzero).mp h).symm.trans (mul_comm y _)
  · exact congrArg (fun a : ℝ => (a : UnitAddCircle)) h.symm

variable [MeasurableSpace UnitAddCircle]

theorem grid_tail (μ : Measure UnitAddCircle)
    {k : ℕ → ℕ} {r : ℕ → ℝ} {N : ℕ}
    (hk : ∀ j, 0 < k j) (limit : Tendsto r atTop (𝓝 0))
    (spacing : ∀ j ≥ N, k (j+1) * r j + k j * r (j+1) ≤ 1) :
    μ {x | k N • x ≠ 0} ≤ ∑' i : ℕ, μ (missed k r (N+i)) := by
  refine le_trans (measure_mono ?_) (measure_iUnion_le (fun i : ℕ => missed k r (N+i)))
  intro x hx
  by_contra h
  have good : ∀ j ≥ N, x ∉ missed k r j := by
    intro j hj bad
    apply h
    exact Set.mem_iUnion.mpr ⟨j-N, by simpa [Nat.add_sub_of_le hj] using bad⟩
  exact hx (no_misses hk limit spacing good).1

theorem rational_of_summable_misses {μ : Measure UnitAddCircle}
    {k : ℕ → ℕ} {r : ℕ → ℝ}
    (hk : ∀ j, 0 < k j) (limit : Tendsto r atTop (𝓝 0))
    (spacing : ∀ j, k (j+1) * r j + k j * r (j+1) ≤ 1)
    (cost : ∑' j, μ (missed k r j) ≠ ∞) :
    ∀ᵐ x ∂μ, x ∈ rationalPoints := by
  filter_upwards [ae_eventually_notMem cost] with x hx
  obtain ⟨N, good⟩ := eventually_atTop.mp hx
  exact (no_misses hk limit (fun j _ => spacing j) good).2

theorem rational_of_bounds {μ : Measure UnitAddCircle} [IsFiniteMeasure μ]
    {k : ℕ → ℕ} {r budget : ℕ → ℝ}
    (hk : ∀ j, 0 < k j) (limit : Tendsto r atTop (𝓝 0))
    (spacing : ∀ j, k (j+1) * r j + k j * r (j+1) ≤ 1)
    (cost : ∀ j, μ.real (missed k r j) ≤ budget j)
    (total : Summable budget) :
    ∀ᵐ x ∂μ, x ∈ rationalPoints := by
  have pos : ∀ j, 0 ≤ budget j := fun j => (measureReal_nonneg).trans (cost j)
  apply rational_of_summable_misses hk limit spacing
  refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∑' j, budget j)))
  rw [ENNReal.ofReal_tsum_of_nonneg pos total]
  refine ENNReal.tsum_le_tsum fun j => ?_
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (pos j)).mpr (cost j)

end ReturnEntropy
