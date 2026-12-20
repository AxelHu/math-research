import TangentChains.LiftRows

/-! Vary the last ball together with its auxiliary coordinate. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

variable {n : ℕ} {k : Fin n} {b : Rows n} {x : Vec n} {u : ℝ}

def changeRow (b : Rows n) (k : Fin n) (x : Vec n) (u : ℝ) : Rows n :=
  ((fun i j => b.1 i j + if i = k then x j - b.1 k j else 0),u)

theorem changeRow_mem (hk : k.val + 1 = n) (hb : b ∈ rows k)
    (hx : sq x + u^2 ≤ 1) : changeRow b k x u ∈ rows k := by
  have he : (changeRow b k x u).1 k = x := by
    ext j
    simp [changeRow]
  constructor
  · intro i
    by_cases hi : i = k
    · rw [hi,he]
      exact ⟨by linarith only [hx,sq_nonneg u],fun j hj => by omega⟩
    have he' : (changeRow b k x u).1 i = b.1 i := by
      ext j
      simp [changeRow,hi]
    rw [he']
    exact hb.1 i
  rw [he]
  exact hx

theorem changeRow_position (b : Rows n) (k : Fin n) (x : Vec n) (u : ℝ) :
    position (changeRow b k x u) - position b = x - b.1 k := by
  ext j
  simp [position,changeRow,Finset.sum_add_distrib]

theorem changeRow_defect (b : Rows n) (k : Fin n) (x : Vec n) (u : ℝ) :
    defect (changeRow b k x u) - defect b =
      (u - b.2) - orientation k * (x k - b.1 k k) := by
  have he (i : Fin n) : 1 - orientation i * (changeRow b k x u).1 i i =
      (1 - orientation i * b.1 i i) -
      if i = k then orientation k * (x k - b.1 k k) else 0 := by
    by_cases hi : i = k
    · simp [hi,changeRow]
      ring
    simp [hi,changeRow]
  simp only [defect,he,Finset.sum_sub_distrib]
  simp [changeRow]
  ring

end TangentChains.Marked
