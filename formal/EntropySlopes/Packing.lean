import EntropySlopes.VisitSum
import Mathlib.Data.Real.Sqrt

/-!
# A packing bound for overlapping good sets

All weights may be nonuniform. The order on the scales is used only
to charge a pair to its later member.
-/

open Finset

noncomputable section

namespace EntropySlopes

variable {α : Type*} {μ : α → ℝ}

/-- Total weight in the given finite set. -/
def mass (μ : α → ℝ) (S : Finset α) : ℝ := ∑ x ∈ S, μ x

theorem mass_nonneg (hμ : ∀ x, 0 ≤ μ x) (S : Finset α) : 0 ≤ mass μ S :=
  sum_nonneg fun x _ => hμ x

theorem mass_mono (hμ : ∀ x, 0 ≤ μ x) {A B : Finset α} (h : A ⊆ B) :
    mass μ A ≤ mass μ B :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => hμ x

variable [DecidableEq α]

private theorem triangle_split (T : Finset ℕ) (F : ℕ → Finset α) :
    (∑ i ∈ T, ∑ j ∈ T, mass μ (F i ∩ F j)) =
    (∑ i ∈ T, mass μ (F i)) +
    2 * ∑ i ∈ T, ∑ j ∈ T with j < i, mass μ (F i ∩ F j) := by
  have h (i j : ℕ) :
      mass μ (F i ∩ F j) =
      (if j = i then mass μ (F i) else 0) +
        (if j < i then mass μ (F i ∩ F j) else 0) +
        (if i < j then mass μ (F j ∩ F i) else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', not_lt_of_ge h.le, inter_comm]
    · subst j
      simp
    · simp [h, h.ne, not_lt_of_ge h.le]
  conv_lhs =>
    arg 2
    ext i
    arg 2
    ext j
    rw [h]
  simp_rw [sum_add_distrib]
  have hd : (∑ i ∈ T, ∑ j ∈ T, if j = i then mass μ (F i) else 0) =
      ∑ i ∈ T, mass μ (F i) := by
    apply sum_congr rfl
    intro i hi
    simp [hi]
  rw [hd, sum_comm (f := fun i j => if i < j then mass μ (F j ∩ F i) else 0)]
  simp_rw [sum_filter]
  ring

variable [Fintype α]

theorem mass_as_indicator (S : Finset α) :
    mass μ S = ∑ x, if x ∈ S then μ x else 0 := by
  rw [← sum_filter]
  simp [mass]

private theorem mass_second_moment (hμ : ∀ x, 0 ≤ μ x)
    (T : Finset ℕ) (F : ℕ → Finset α) :
    (∑ i ∈ T, mass μ (F i))^2 ≤
      mass μ univ * ∑ i ∈ T, ∑ j ∈ T, mass μ (F i ∩ F j) := by
  let f (x : α) := Real.sqrt (μ x)
  let g (x : α) := ∑ i ∈ T, if x ∈ F i then f x else 0
  have hs (x : α) : f x ^ 2 = μ x := Real.sq_sqrt (hμ x)
  have hfg : (∑ x, f x * g x) = ∑ i ∈ T, mass μ (F i) := by
    simp only [g, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [mass_as_indicator]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ F i <;> simp [hx, ← pow_two, hs]
  have hgg : (∑ x, g x ^ 2) = ∑ i ∈ T, ∑ j ∈ T, mass μ (F i ∩ F j) := by
    simp only [g, pow_two, sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [mass_as_indicator]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ F i <;> by_cases hy : x ∈ F j <;>
      simp [hx, hy, ← pow_two, hs]
  have h := sum_mul_sq_le_sq_mul_sq univ f g
  rw [hfg, hgg] at h
  simp only [hs] at h
  exact h

/-- Cauchy--Schwarz costs only the average earlier overlap, with no
factor depending on the number of selected scales. -/
theorem pack_earlier (hμ : ∀ x, 0 ≤ μ x)
    (T : Finset ℕ) (F : ℕ → Finset α) {δ K w : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hw : 0 < w)
    (hwF : ∀ i ∈ T, w ≤ mass μ (F i))
    (hits : ∀ i ∈ T, δ * (∑ j ∈ T with j < i, mass μ (F i ∩ F j))
      ≤ K * mass μ (F i)) :
    δ * (T.card * w) ≤ mass μ univ * (δ + 2*K) := by
  have h0 := mass_nonneg hμ univ
  by_cases ht : T.Nonempty
  · let W := ∑ i ∈ T, mass μ (F i)
    have hl : T.card * w ≤ W := by
      simpa using sum_le_sum hwF
    have hW : 0 < W := lt_of_lt_of_le
      (mul_pos (Nat.cast_pos.mpr (card_pos.mpr ht)) hw) hl
    have hh := sum_le_sum hits
    rw [← mul_sum, ← mul_sum] at hh
    have hm := mass_second_moment hμ T F
    rw [triangle_split] at hm
    refine (mul_le_mul_of_nonneg_left hl hδ.le).trans ?_
    apply le_of_mul_le_mul_right _ hW
    dsimp [W]
    linarith only [mul_le_mul_of_nonneg_left hh h0, mul_le_mul_of_nonneg_left hm hδ.le]
  · rw [not_nonempty_iff_eq_empty.mp ht]
    simp only [card_empty, Nat.cast_zero, zero_mul, mul_zero]
    positivity

end EntropySlopes
