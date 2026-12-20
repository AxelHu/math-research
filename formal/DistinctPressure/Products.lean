import DistinctPressure.GuardedTail
import DistinctPressure.DefectScales

/-!
# Identifying the target law

A distinct product is a point of the finite subtype of the monoid.
The metric on the subtype can be pulled back from products with a common
inner factor. The pressure, the Gibbs law and the labels use one support.
-/

noncomputable section

namespace DistinctPressure.Scale

open Finset

variable {α : Type*} [Monoid α] {S : Pressure.System α} {n : ℕ} {p : α → ℝ}

abbrev Support (S : Pressure.System α) (n : ℕ) := ↥(S.maps n)

def law (S : Pressure.System α) (n : ℕ) (p : α → ℝ) : Support S n → ℝ :=
  fun x => p x

theorem support_nonempty (S : Pressure.System α) (n : ℕ) :
    Nonempty (Support S n) := by
  obtain ⟨x, hx⟩ := S.maps_nonempty n
  exact ⟨⟨x, hx⟩⟩

theorem support_card (S : Pressure.System α) (n : ℕ) :
    (Fintype.card (Support S n) : ℝ) ≤ (S.letters.card : ℝ) ^ n := by
  rw [Fintype.card_coe]
  exact_mod_cast S.maps_card n

theorem law_positive (hp : S.Target n p) (u : Support S n) : 0 < law S n p u :=
  hp.positive u.property

theorem law_total (hp : S.Target n p) : ∑ u, law S n p u = 1 := by
  rw [← hp.total]
  exact sum_attach (S.maps n) p

theorem identity_mass {X : Type*} [Fintype X] (p : X → ℝ) (u : X) :
    CollisionSum.mass p id u = p u := by
  classical
  unfold CollisionSum.mass
  rw [sum_eq_single u]
  · exact fun _ hy hne => False.elim (hne (mem_filter.mp hy).2)
  · exact fun h => False.elim (h (mem_filter.mpr ⟨mem_univ _, rfl⟩))

theorem law_entropy (S : Pressure.System α) (n : ℕ) (p : α → ℝ) :
    CollisionSum.entropy (law S n p) id = Pressure.entropy (S.maps n) p := by
  classical
  have h (u : Support S n) : CollisionSum.mass (law S n p) id u = p u := by
    exact identity_mass (law S n p) u
  rw [CollisionSum.entropy, Pressure.entropy, ← sum_attach (S.maps n), neg_div, div_eq_mul_inv,
    sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [h, law, Pressure.bits]
  ring

/-- This bound is uniform in n. Taking n sufficiently large absorbs it
in any requested per-letter accuracy. -/
theorem small_total (n : ℕ) :
    2 * ((8 : ℝ)^n)⁻¹ / Real.log 2 ≤ 2 / Real.log 2 := by
  have h := one_le_pow₀ (show (1 : ℝ) ≤ 8 by norm_num) (n := n)
  have h' : ((8 : ℝ)^n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
  exact div_le_div_of_nonneg_right (by linarith only [h']) Pressure.log_two_pos.le

end DistinctPressure.Scale
