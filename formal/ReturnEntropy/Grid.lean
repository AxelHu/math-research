import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory Filter
open scoped Topology ENNReal

/-! Separation of consecutive rational grids and eventual exact recovery. -/
noncomputable section
namespace ReturnEntropy

def roundedGrid (x : ℝ) (k : ℕ) : ℝ := (round (k * x) : ℝ) / k

theorem nearest_error (x : ℝ) {k : ℕ} (hk : 0 < k) :
    k * |x - roundedGrid x k| = ‖k • (x : UnitAddCircle)‖ := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq]
  have h : (0 : ℝ) < k := by exact_mod_cast hk
  unfold roundedGrid
  rw [← abs_of_pos h, ← abs_mul, abs_of_pos h, mul_sub, mul_div_cancel₀ _ h.ne']

theorem grid_gap (x : ℝ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (different : roundedGrid x k ≠ roundedGrid x l) :
    1 ≤ l * ‖k • (x : UnitAddCircle)‖ + k * ‖l • (x : UnitAddCircle)‖ := by
  let u := round (k * x)
  let v := round (l * x)
  have h : (0 : ℝ) < k := by exact_mod_cast hk
  have h' : (0 : ℝ) < l := by exact_mod_cast hl
  have unequal : (u : ℝ) * l ≠ v * (k : ℝ) := by
    intro he
    exact different ((div_eq_div_iff h.ne' h'.ne').mpr he)
  have nz : u * (l : ℤ) - v * (k : ℤ) ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    exact_mod_cast unequal
  have lower : (1 : ℤ) ≤ |u * (l : ℤ) - v * (k : ℤ)| := by
    have := abs_pos.mpr nz
    omega
  have realLower : (1 : ℝ) ≤ |(u : ℝ) * l - v * (k : ℝ)| := by
    exact_mod_cast lower
  rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul,
    nsmul_eq_mul, nsmul_eq_mul, UnitAddCircle.norm_eq, UnitAddCircle.norm_eq]
  refine realLower.trans ?_
  have diff : (u : ℝ) * l - v * (k : ℝ) =
      (k : ℝ) * (l * x - v) - (l : ℝ) * (k * x - u) := by ring
  rw [diff]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos h, abs_of_pos h', add_comm]

/-- Once the joint error is below the lattice spacing, the selected
rational is already the target point. No divisibility assumption is needed. -/
theorem exact_grid {x : ℝ} {k : ℕ → ℕ} {r : ℕ → ℝ} {N : ℕ}
    (hk : ∀ j, 0 < k j) (limit : Tendsto r atTop (𝓝 0))
    (spacing : ∀ j ≥ N, k (j+1) * r j + k j * r (j+1) ≤ 1)
    (good : ∀ j ≥ N, ‖k j • (x : UnitAddCircle)‖ < r j) :
    x = roundedGrid x (k N) := by
  have same : ∀ j ≥ N, roundedGrid x (k j) = roundedGrid x (k N) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [← ih]
      symm
      by_contra diff
      have step := grid_gap x (hk j) (hk (j+1)) diff
      have h : (0 : ℝ) < k j := by exact_mod_cast hk j
      have h' : (0 : ℝ) < k (j+1) := by exact_mod_cast hk (j+1)
      exact (not_lt_of_ge (spacing j hj)) (step.trans_lt (add_lt_add
        (mul_lt_mul_of_pos_left (good j hj) h')
        (mul_lt_mul_of_pos_left (good (j+1) (by omega)) h)))
  have bound : |x - roundedGrid x (k N)| ≤ 0 := by
    apply ge_of_tendsto limit
    filter_upwards [eventually_ge_atTop N] with j hj
    rw [← same j hj]
    have h : (1 : ℝ) ≤ k j := Nat.one_le_cast.mpr (hk j)
    apply le_trans (le_mul_of_one_le_left (abs_nonneg _) h)
    rw [nearest_error x (hk j)]
    exact (good j hj).le
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm bound (abs_nonneg _)))

end ReturnEntropy
