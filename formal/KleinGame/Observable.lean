import KleinGame.Rules

/-!
# Local observables and their fourfold product

The product matrix has a single nonzero entry in each column. Its
phase is the sum of the four local phase indices, including the
output flip at player 3 on question 3.
-/

noncomputable section
namespace KleinGame

def observable (a s : Q) : Site :=
  Matrix.of fun v u => if v = move s u then phase (exponent a s u) else 0

theorem observable_entry (a s v u : Q) :
    observable a s v u = if v = move s u then phase (exponent a s u) else 0 := rfl

theorem hermitian (a s : Q) : (observable a s).IsHermitian := by
  apply Matrix.ext
  intro v u
  rw [Matrix.conjTranspose_apply, observable_entry, observable_entry]
  by_cases he : u = move s v
  · rw [if_pos he, he, twice, if_pos rfl]
    exact phase_inverse (oppose a s v)
  have hn : v ≠ move s u := fun h => he (by rw [h, twice])
  rw [if_neg he, if_neg hn, star_zero]

theorem involution (a s : Q) : observable a s * observable a s = 1 := by
  apply Matrix.ext
  intro v u
  rw [Matrix.mul_apply, Finset.sum_eq_single (move s u)]
  · rw [observable_entry, observable_entry, if_pos rfl, twice, Matrix.one_apply]
    by_cases he : v = u
    · rw [if_pos he, if_pos he, mul_comm, ← phase_add, oppose, phase_zero]
    rw [if_neg he, if_neg he, zero_mul]
  · intro w _ hw
    rw [observable_entry a s w u, if_neg hw, mul_zero]
  simp

theorem row_entry (x : Row) (v u : Basis) :
    rowMatrix observable x v u = if v = turn x u then phase (power x u) else 0 := by
  rw [rowMatrix, Matrix.of_apply]
  split
  · rename_i he
    subst v
    simp only [observable_entry, turn, if_true, power, Fin.prod_univ_four,
      Fin.sum_univ_four, phase_add]
  rename_i hn
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hn
  exact Finset.prod_eq_zero (Finset.mem_univ a)
    (by rw [observable_entry, if_neg (show v a ≠ move (ask x a) (u a) from ha)])

theorem action (x : Row) (w : Basis → ℂ) (u : Basis) :
    (rowMatrix observable x).mulVec w (turn x u) = phase (power x u) * w u := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single u]
  · rw [row_entry, if_pos rfl]
  · intro y _ hy
    have he : turn x u ≠ turn x y := fun h => hy
      (by simpa only [turn_twice] using congrArg (turn x) h.symm)
    rw [row_entry, if_neg he, zero_mul]
  simp

end KleinGame
