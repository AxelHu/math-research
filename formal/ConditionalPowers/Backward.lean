import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
Weighted backward iteration on a finite branching tree.
One state space suffices by padding all levels with unused nodes.
Q denotes the tilted path masses, with all preceding losses divided out.
-/

namespace ConditionalPowers
open Finset
variable {ι : Type*} [Fintype ι]

theorem tilt_step (K : ι → ι → ℝ) (Q Q' V V' g : ι → ℝ) (C : ℝ)
    (hQ : ∀ i, 0 ≤ Q i) (hg : ∀ i, 0 < g i)
    (hQ' : ∀ j, Q' j = ∑ i, Q i / g i * K i j)
    (hstep : ∀ i, ∑ j, K i j * V' j ≤ C * g i * V i) :
    ∑ j, Q' j * V' j ≤ C * ∑ i, Q i * V i := by
  simp_rw [hQ', sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [mul_assoc, ← mul_sum]
  calc
    _ ≤ Q i / g i * (C * g i * V i) :=
      mul_le_mul_of_nonneg_left (hstep i) (div_nonneg (hQ i) (hg i).le)
    _ = _ := by
      have hn := (hg i).ne'
      field_simp

/-- The weights may depend on the entire past.  The one-step hypothesis
is available after fixing all copies' histories at the beginning of a block. -/
theorem tilt_iterate (K : ℕ → ι → ι → ℝ) (Q V g : ℕ → ι → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hQ : ∀ n i, 0 ≤ Q n i) (hg : ∀ n i, 0 < g n i)
    (hQ' : ∀ n j, Q (n+1) j = ∑ i, Q n i / g n i * K n i j)
    (hstep : ∀ n i, ∑ j, K n i j * V (n+1) j ≤ C * g n i * V n i)
    (n : ℕ) :
    ∑ j, Q n j * V n j ≤ C ^ n * ∑ i, Q 0 i * V 0 i := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (tilt_step _ _ _ _ _ _ _ (hQ n) (hg n) (hQ' n) (hstep n)).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih hC

/-- Read an event at the last level, undoing the tilt only on leaves
where the total path cost is small. -/
theorem retained_mass (P Q V R : ι → ℝ) (a : Finset ι)
    (hQ : ∀ i, 0 ≤ Q i) (hV : ∀ i, 0 ≤ V i)
    {u c L : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hr : ∀ i ∈ a, P i ≤ u * Q i)
    (he : ∀ i ∈ a, R i ≤ P i * (c * V i))
    (hb : ∑ i, Q i * V i ≤ L) :
    ∑ i ∈ a, R i ≤ u * c * L := by
  calc
    _ ≤ ∑ i ∈ a, u * c * (Q i * V i) := by
      refine sum_le_sum fun i hi => (he _ hi).trans ?_
      have h := mul_le_mul_of_nonneg_right (hr i hi) (mul_nonneg hc (hV i))
      linarith
    _ ≤ u * c * L := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg (subset_univ a)
          (fun i _ _ => mul_nonneg (hQ i) (hV i))).trans hb) (mul_nonneg hu hc)

/-- Applying a common scale to all copies yields the affine target update. -/
theorem target_update {s σ : ℝ} (hs : σ ≠ 0) (y m m' : ℝ) :
    s / σ * (y - m') = (s * (y - m) - s * (m' - m)) / σ := by
  field_simp
  ring

end ConditionalPowers
