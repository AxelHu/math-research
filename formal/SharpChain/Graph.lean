import SharpChain.Augment
import SharpChain.Edges
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option

noncomputable section

namespace SharpChain

open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

def edgeCount (R : X → Y → Prop) : ℕ :=
  ∑ x, ∑ y, if R x y then 1 else 0

def cell (p : Prop) : ℝ := if p then 1 else 0

theorem count_complement (R : X → Y → Prop) :
    edgeCount R + missingCount R = Fintype.card X * Fintype.card Y := by
  simp only [edgeCount, missingCount, outsideCount, ← Finset.sum_add_distrib]
  have h1 : ∀ p : Prop, (if p then 1 else 0 : ℕ) + (if p then 0 else 1) = 1 := by
    intro p
    split <;> rfl
  simp [h1]

theorem count_cast (R : X → Y → Prop) :
    (edgeCount R : ℝ) = ∑ x, ∑ y, cell (R x y) := by
  simp only [edgeCount, cell, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

variable {R : X → Y → Prop}

omit [Fintype X] [Fintype Y] in
theorem FourFree.flip (h : FourFree R) : FourFree (fun y x => R x y) := by
  intro y z x w h₁ h₂ h₃ h₄
  exact (h h₁ h₃ h₂ h₄).symm

omit [Fintype X] in
theorem FourFree.common (h : FourFree R) (x z : X) :
    ∑ y, cell (R x y) * cell (R z y) ≤
    (1 - (if x = z then 1 else 0)) + if x = z then ∑ y, cell (R x y) else 0 := by
  by_cases hx : x = z
  · subst z
    simp only [if_true, sub_self, zero_add]
    exact Finset.sum_le_sum fun y _ => by unfold cell; split <;> norm_num
  simp only [if_neg hx, sub_zero, add_zero]
  by_cases he : ∃ y, R x y ∧ R z y
  · obtain ⟨y, hy, hz⟩ := he
    rw [Finset.sum_eq_single y]
    · simp [cell, hy, hz]
    · intro w _ hw
      by_cases hu : R x w
      · have hv : ¬ R z w := fun hv => hw ((h hy hu hz hv).resolve_left hx).symm
        simp [cell, hv]
      · simp [cell, hu]
    · simp
  · rw [Finset.sum_eq_zero]
    · norm_num
    · intro y _
      by_cases hy : R x y
      · have hz : ¬ R z y := fun h' => he ⟨y, hy, h'⟩
        simp [cell, hz]
      · simp [cell, hy]

theorem FourFree.column_squares (h : FourFree R) :
    ∑ y, (∑ x, cell (R x y)) ^ 2 ≤
    (Fintype.card X : ℝ) * (Fintype.card X - 1) + edgeCount R := by
  calc
    _ = ∑ x, ∑ z, ∑ y, cell (R x y) * cell (R z y) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => mul_comm _ _
    _ ≤ ∑ x, ∑ z, ((1 - (if x = z then 1 else 0)) +
            if x = z then ∑ y, cell (R x y) else 0) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => h.common x z
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Fintype.sum_ite_eq,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, count_cast]
      ring

/-- Double counting pairs of neighbors and one application of Cauchy's inequality. -/
theorem FourFree.quadratic (h : FourFree R) :
    (edgeCount R : ℝ) * (edgeCount R - Fintype.card Y) ≤
      (Fintype.card Y : ℝ) * Fintype.card X * (Fintype.card X - 1) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Y => (1 : ℝ))
    (fun y => ∑ x, cell (R x y))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hc
  rw [Finset.sum_comm, ← count_cast] at hc
  have hb := mul_le_mul_of_nonneg_left h.column_squares (Nat.cast_nonneg (α := ℝ)
    (Fintype.card Y))
  linarith only [hc, hb]

end SharpChain
