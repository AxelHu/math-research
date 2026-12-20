import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DerivativeDecay.Damping

open scoped BigOperators

/-- A lower bound on selected mass gives a lower bound on selected square
energy in one row.  Neither the masses nor the row sum need be positive. -/
theorem row_selected_energy {J : Type*} [Fintype J]
    (p h : J → ℝ) (E : Finset J) {δ C : ℝ}
    (hp : ∀ j, 0 ≤ p j) (hh : ∀ j, 0 ≤ h j) (hδ : 0 ≤ δ)
    (hE : δ * (∑ j, p j) ≤ ∑ j ∈ E, p j)
    (hC : ∀ j k, h j ≤ C * h k) :
    δ * (∑ j, p j * h j ^ 2) ≤ C ^ 2 * ∑ j ∈ E, p j * h j ^ 2 := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h_empty =>
    letI := h_empty
    simp [Finset.eq_empty_of_isEmpty E]
  | inr h_inhab =>
    letI := h_inhab
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
    have htop : (∑ j, p j * h j ^ 2) ≤ (∑ j, p j) * h m ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hh j) (hm j (Finset.mem_univ _)) 2) (hp j)
    calc
      δ * (∑ j, p j * h j ^ 2) ≤ δ * ((∑ j, p j) * h m ^ 2) :=
        mul_le_mul_of_nonneg_left htop hδ
      _ = (δ * ∑ j, p j) * h m ^ 2 := (mul_assoc _ _ _).symm
      _ ≤ (∑ j ∈ E, p j) * h m ^ 2 :=
        mul_le_mul_of_nonneg_right hE (sq_nonneg _)
      _ = ∑ j ∈ E, p j * h m ^ 2 := Finset.sum_mul ..
      _ ≤ ∑ j ∈ E, p j * ((C * h j) ^ 2) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hh m) (hC m j) 2) (hp j)
      _ = C ^ 2 * ∑ j ∈ E, p j * h j ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- A rowwise selected-mass lower bound forces contraction of the whole
finite table when the selected amplitudes, not their energies, are damped. -/
theorem finite_partition_damping {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (p h : I → J → ℝ) (E : I → Finset J) {δ θ C : ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (hh : ∀ i j, 0 ≤ h i j)
    (hδ : δ ∈ Set.Icc 0 1) (hθ : θ ∈ Set.Icc 0 1) (hC : 1 ≤ C)
    (hmass : ∀ i, δ * (∑ j, p i j) ≤ ∑ j ∈ E i, p i j)
    (hcomp : ∀ i j k, h i j ≤ C * h i k) :
    (∑ i, ∑ j, p i j * (if j ∈ E i then (1 - θ) * h i j else h i j) ^ 2) ≤
      (1 - θ * (2 - θ) * δ / C ^ 2) * ∑ i, ∑ j, p i j * h i j ^ 2 := by
  let T := ∑ i, ∑ j, p i j * h i j ^ 2
  let S := ∑ i, ∑ j ∈ E i, p i j * h i j ^ 2
  have selected : δ * T ≤ C ^ 2 * S := by
    dsimp only [T, S]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      row_selected_energy (p i) (h i) (E i) (hp i) (hh i) hδ.1 (hmass i) (hcomp i)
  have lower : δ * T / C ^ 2 ≤ S := by
    apply (div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one hC) 2)).2
    simpa only [mul_comm S] using selected
  let a := θ * (2 - θ)
  have ha : 0 ≤ a := mul_nonneg hθ.1 (by linarith [hθ.2])
  have loss : (∑ i, ∑ j, p i j * (if j ∈ E i then (1 - θ) * h i j else h i j) ^ 2)
      = T - a * S := by
    dsimp only [T, S]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have filter_eq : (∑ j ∈ E i, p i j * h i j ^ 2) =
        ∑ j, if j ∈ E i then p i j * h i j ^ 2 else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [filter_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ E i
    · simp only [hj, if_pos, a]
      ring
    · simp [hj]
  rw [loss]
  calc
    T - a * S ≤ T - a * (δ * T / C ^ 2) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left lower ha) _
    _ = (1 - θ * (2 - θ) * δ / C ^ 2) * T := by dsimp only [a]; ring

end DerivativeDecay.Damping
