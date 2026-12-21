import CutOverlaps.WordIndex

/-! Two-sided multiplicative comparisons can be chained without
dividing by a distance that might vanish. -/

noncomputable section
namespace CutOverlaps.TestGeometry

structure Comparable (C x y : ℝ) : Prop where
  cost : 0 ≤ C
  left : 0 ≤ x
  right : 0 ≤ y
  upper : x ≤ C*y
  lower : y ≤ C*x

namespace Comparable

variable {C D x y z t : ℝ}

theorem symm (h : Comparable C x y) : Comparable C y x :=
  ⟨h.cost,h.right,h.left,h.lower,h.upper⟩

theorem mono (h : Comparable C x y) (le : C ≤ D) : Comparable D x y :=
  ⟨h.cost.trans le,h.left,h.right,
    h.upper.trans (mul_le_mul_of_nonneg_right le h.right),
    h.lower.trans (mul_le_mul_of_nonneg_right le h.left)⟩

theorem trans (h : Comparable C x y) (q : Comparable D y z) :
    Comparable (C*D) x z := by
  refine ⟨mul_nonneg h.cost q.cost,h.left,q.right,?_,?_⟩
  · rw [mul_assoc]
    exact h.upper.trans (mul_le_mul_of_nonneg_left q.upper h.cost)
  rw [mul_comm C D,mul_assoc]
  exact q.lower.trans (mul_le_mul_of_nonneg_left h.lower q.cost)

theorem mul (h : Comparable C x y) (q : Comparable D z t) :
    Comparable (C*D) (x*z) (y*t) := by
  refine ⟨mul_nonneg h.cost q.cost,mul_nonneg h.left q.left,mul_nonneg h.right q.right,?_,?_⟩
  · exact (mul_le_mul h.upper q.upper q.left (mul_nonneg h.cost h.right)).trans_eq
      (mul_mul_mul_comm _ _ _ _)
  exact (mul_le_mul h.lower q.lower q.right (mul_nonneg h.cost h.left)).trans_eq
    (mul_mul_mul_comm _ _ _ _)

theorem scale (h : Comparable C x y) (p : 0 ≤ t) : Comparable C (t*x) (t*y) := by
  refine ⟨h.cost,mul_nonneg p h.left,mul_nonneg p h.right,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left h.upper p).trans_eq (mul_left_comm _ _ _)
  exact (mul_le_mul_of_nonneg_left h.lower p).trans_eq (mul_left_comm _ _ _)

theorem scale_right (h : Comparable C x y) (p : 0 ≤ t) : Comparable C (x*t) (y*t) := by
  rw [mul_comm x,mul_comm y]
  exact h.scale p

theorem normalize (h : Comparable C x y) (p : 0 < y) : Comparable C (y⁻¹*x) 1 := by
  simpa only [inv_mul_cancel₀ p.ne'] using h.scale (inv_pos.mpr p).le

end Comparable
end CutOverlaps.TestGeometry
