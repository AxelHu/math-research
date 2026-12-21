import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite unnormalised coarse-row and fine-cell estimates. No positivity
of individual row masses or of the total mass is needed. -/

open scoped BigOperators

namespace SmoothDissonance.Collisions

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A zero-mass row has zero weight in every cell and makes no contribution. -/
theorem zero_mass_row (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hzero : ∑ j, p j = 0) :
    (∀ j, p j = 0) ∧ Real.sqrt (∑ j, (p j)^2) = 0 := by
  have hz : ∀ j, p j = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp hzero j (Finset.mem_univ j)
  exact ⟨hz, by simp [hz]⟩

/-- The rowwise estimate, with the degenerate case recorded explicitly. -/
theorem row_collision_le (p : J → ℝ) (m B : ℝ) (hp : ∀ j, 0 ≤ p j)
    (hrow : ∑ j, p j = m) (hcap : ∀ j, p j ≤ B) :
    Real.sqrt (∑ j, (p j)^2) ≤ Real.sqrt (B * m) := by
  by_cases hz : m = 0
  · rw [(zero_mass_row p hp (hrow.trans hz)).2, hz, mul_zero, Real.sqrt_zero]
  · apply Real.sqrt_le_sqrt
    calc
      ∑ j, (p j)^2 ≤ ∑ j, B * p j := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (hcap j) (hp j)
      _ = B * m := by rw [← Finset.mul_sum, hrow]

/-- Summing the row energies against arbitrary coarse weights of total at most C. -/
theorem unnormalized_collision_sum (m M : I → ℝ) (p : I → J → ℝ) (r C : ℝ)
    (hm : ∀ i, 0 ≤ m i) (hM : ∀ i, 0 ≤ M i) (hr : 0 ≤ r)
    (hC : ∑ i, M i ≤ C) (hp : ∀ i j, 0 ≤ p i j)
    (hrow : ∀ i, ∑ j, p i j = m i) (hcap : ∀ i j, p i j ≤ r * M i) :
    (∑ i, Real.sqrt (∑ j, (p i j)^2)) ≤ Real.sqrt (r * C * ∑ i, m i) := by
  have htot : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => hm i
  calc
    _ ≤ ∑ i, Real.sqrt ((r * M i) * m i) :=
      Finset.sum_le_sum fun i _ => row_collision_le _ _ _ (hp i) (hrow i) (hcap i)
    _ ≤ _ := by
      apply Real.le_sqrt_of_sq_le
      calc
        _ ≤ (∑ i, r * M i) * ∑ i, m i :=
          Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
            (fun i _ => mul_nonneg hr (hM i)) (fun i _ => hm i)
            (fun i _ => Real.sq_sqrt (mul_nonneg (mul_nonneg hr (hM i)) (hm i)))
        _ ≤ r * C * ∑ i, m i := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hr) htot

/-- Double counting weights of source rows, using their incoming degrees, not
the numbers of neighbours of individual destination rows. -/
theorem sum_neighbor_mass_le [DecidableEq I] (N : I → Finset I) (m : I → ℝ)
    (D : ℕ) (hm : ∀ i, 0 ≤ m i)
    (hdeg : ∀ k, (Finset.univ.filter (fun i => k ∈ N i)).card ≤ D) :
    (∑ i, ∑ k ∈ N i, m k) ≤ (D : ℝ) * ∑ k, m k := by
  calc
    _ = ∑ i, ∑ k, if k ∈ N i then m k else 0 := by simp
    _ = ∑ k, ∑ i, if k ∈ N i then m k else 0 := Finset.sum_comm
    _ = ∑ k, ((Finset.univ.filter (fun i => k ∈ N i)).card : ℝ) * m k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ k, (D : ℝ) * m k := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg k)) (hm k)
    _ = _ := (Finset.mul_sum ..).symm

/-- Bounded neighbour overlap yields a bound linear in the unnormalised total mass. -/
theorem neighbor_collision_sum [DecidableEq I] (N : I → Finset I)
    (m : I → ℝ) (p : I → J → ℝ) (r : ℝ) (D : ℕ)
    (hm : ∀ i, 0 ≤ m i) (hr : 0 ≤ r) (hp : ∀ i j, 0 ≤ p i j)
    (hrow : ∀ i, ∑ j, p i j = m i)
    (hcap : ∀ i j, p i j ≤ r * ∑ k ∈ N i, m k)
    (hdeg : ∀ k, (Finset.univ.filter (fun i => k ∈ N i)).card ≤ D) :
    (∑ i, Real.sqrt (∑ j, (p i j)^2)) ≤ Real.sqrt (r * (D : ℝ)) * ∑ i, m i := by
  have htot : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => hm i
  calc
    _ ≤ Real.sqrt (r * ((D : ℝ) * ∑ i, m i) * ∑ i, m i) :=
      unnormalized_collision_sum m (fun i => ∑ k ∈ N i, m k) p r _
        hm (fun i => Finset.sum_nonneg fun k _ => hm k) hr
        (sum_neighbor_mass_le N m D hm hdeg) hp hrow hcap
    _ = _ := by
      rw [show r * ((D : ℝ) * ∑ i, m i) * ∑ i, m i =
            (r * (D : ℝ)) * ((∑ i, m i) * ∑ i, m i) by ring,
          Real.sqrt_mul (mul_nonneg hr (Nat.cast_nonneg _)), Real.sqrt_mul_self htot]

end SmoothDissonance.Collisions
