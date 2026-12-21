import CutOverlaps.EliminationProject

/-! Exchange one of the two graph coordinates with the
auxiliary third coordinate. -/

noncomputable section
open MvPolynomial
namespace CutOverlaps.Elimination

variable {p q : Poly} {d : ℕ}

def switch (i : Fin 3) := rename (R := ℂ) (Equiv.swap i (2:Fin 3))

theorem switch_ne (i : Fin 3) (hp : p ≠ 0) : switch i p ≠ 0 := by
  intro zero
  apply hp
  apply rename_injective _ (Equiv.swap i (2:Fin 3)).injective
  exact zero.trans (map_zero _).symm

theorem switch_degree (i k : Fin 3) (p : Poly) :
    degreeOf ((Equiv.swap i 2) k) (switch i p) = degreeOf k p :=
  degreeOf_rename_of_injective (Equiv.swap i 2).injective k

theorem switch_zero (i : Fin 3) (h : p ∈ box d d 0) : degreeOf i (switch i p) ≤ 0 := by
  simpa only [Equiv.swap_apply_right] using (switch_degree i 2 p).trans_le (inside.mp h).2.2

theorem switch_small (i : Fin 3) (h : p ∈ box d d 0) : ∀ j, degreeOf j (switch i p) ≤ d := by
  intro j
  obtain ⟨k,rfl⟩ := (Equiv.swap i 2).surjective j
  rw [switch_degree]
  obtain ⟨x,y,z⟩ := inside.mp h
  fin_cases k
  · exact x
  · exact y
  exact z.trans (Nat.zero_le _)

theorem last {x y z : ℂ} (h : p ∈ box d d 0) :
    eval ![x,y,z] p = eval ![x,y,0] p := by
  apply independent (inside.mp h).2.2
  intro i hi
  fin_cases i <;> simp at hi ⊢

theorem first_switch (x y z : ℂ) (h : p ∈ box d d 0) :
    eval ![x,y,z] (switch 1 p) = eval ![x,z,0] p := by
  rw [switch,eval_rename]
  apply independent (inside.mp h).2.2
  intro i hi
  fin_cases i <;> first | rfl | exact False.elim (hi rfl)

theorem second_switch (x y z : ℂ) (h : p ∈ box d d 0) :
    eval ![x,y,z] (switch 0 p) = eval ![z,y,0] p := by
  rw [switch,eval_rename]
  apply independent (inside.mp h).2.2
  intro i hi
  fin_cases i <;> first | rfl | exact False.elim (hi rfl)

theorem common (hp : p ≠ 0) (hq : q ≠ 0)
    (left : degreeOf 1 p ≤ 0) (right : degreeOf 0 q ≤ 0) : Shared p q 2 := by
  intro h first second i hi
  fin_cases i
  · exact (below hq second 0).trans right
  · exact (below hp first 1).trans left
  exact False.elim (hi rfl)

end CutOverlaps.Elimination
