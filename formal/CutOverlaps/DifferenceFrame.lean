import CutOverlaps.DifferenceScale

/-! One frame bound works at every suffix length, including
length zero. The constant is chosen after the nodes. -/

noncomputable section
open Set Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Interpolate
open Components

variable {A : Type*} {g : A → ℂ → ℂ} {I : Set ℂ}
    (d : Distortion.Data g I) {q : ℕ}

include d in
theorem frames {s : Fin q → I} (inj : Function.Injective s) :
    ∃ D : ℝ, 0 < D ∧ ∀ (z : I) (m : ℕ) (w : Path A),
      Frame (pull g m w) s D (unit g z m w) := by
  let price (ij : Fin q × Fin q) := d.maximum^2 / dist (s ij.1) (s ij.2)
  obtain ⟨c,high⟩ := (Set.finite_range price).bddAbove
  let D := max (max 1 c) (d.maximum^2*diam I)
  have big : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨D,zero_lt_one.trans_le big,fun z m w => ?_⟩
  have pos := (bounds d z m w).1
  constructor
  · intro x y
    have short : d.maximum^2*dist x y ≤ D := (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem d.compact.isBounded x.property y.property)
      (sq_nonneg d.maximum)).trans (le_max_right _ _)
    refine (scale d z x y m w).1.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right short pos.le
  intro i j ne
  have gap := dist_pos.mpr (inj.ne ne)
  have le : d.maximum^2 / dist (s i) (s j) ≤ D :=
    (show price (i,j) ≤ c from high (Set.mem_range_self _)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have aux := mul_le_mul_of_nonneg_right ((div_le_iff₀ gap).mp le)
    (dist_nonneg (x := pull g m w (s i)) (y := pull g m w (s j)))
  apply le_of_mul_le_mul_right _ gap
  rw [mul_right_comm D] at aux
  exact (scale d z (s i) (s j) m w).2.trans aux

end CutOverlaps.Interpolate
