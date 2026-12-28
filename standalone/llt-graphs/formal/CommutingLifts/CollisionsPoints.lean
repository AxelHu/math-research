module
public import CommutingLifts.CollisionsProperCuts

/-!
# Explicit one-cell columns as French skew diagrams
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset Polynomial
open scoped Classical

namespace Four

variable {V C T : Type} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s m n : ℕ}


/-- One cell per column. Inside a piece the successive row coordinates
increase strictly as the column coordinates decrease. -/
structure Points (n k : ℕ) where
  col : Fin n → Fin n
  diag : Fin n → Fin k
  x : Fin n → ℤ
  row : Fin n → ℤ
  onto : ∀ j, ∃ i, col i = j
  sorted : ∀ i j, i ≤ j → diag i ≤ diag j
  separate : ∀ i j, i < j → diag i = diag j → x j < x i ∧ row i < row j
  ordered : ∀ u v, u < v ↔
    x (col u) - row (col u) < x (col v) - row (col v) ∨
    x (col u) - row (col u) = x (col v) - row (col v) ∧ col u < col v

variable {k : ℕ}

def Points.grid (P : Points n k) : Grid (Fin n) (Fin n) (Fin k) where
  col := P.col
  row := P.row ∘ P.col
  diag := P.diag
  x := P.x
  lo := P.row
  hi := P.row
  sorted := fun _ _ => P.sorted _ _
  bounds := fun i j h e => by
    obtain ⟨a,b⟩ := P.separate i j h e
    exact ⟨a,b.le,b.le⟩
  low := fun _ => le_rfl
  high := fun _ => le_rfl
  full := fun a y h hy => by
    obtain ⟨i,hi⟩ := P.onto a
    exact ⟨i,hi,by rw [Function.comp_apply,hi,h.antisymm hy]⟩
  between := fun i j h e h' _ => ((P.separate i j h e).2.not_ge h').elim
  order := P.ordered

theorem Points.free (P : Points n k) : Free P.grid := by
  intro i j
  constructor
  · rintro ⟨a,b⟩
    change P.row (P.col i) = P.row (P.col j) + 1 at b
    change P.col i = P.col j at a
    rw [a] at b
    omega
  intro h
  have he := P.grid.leftward h.1 (show P.grid.x (P.grid.col i) <
    P.grid.x (P.grid.col j) by rw [h.2.1]; omega)
  exact (P.separate _ _ he h.1.symm).2.ne h.2.2.symm

theorem darts_eq {g : Grid (Fin n) (Fin n) (Fin k)} {E : Finset (Fin n × Fin n)}
    (h : ∀ i j, directed g i j ↔ (i,j) ∈ E) : darts g = E := by
  ext ⟨i,j⟩
  simp [darts,h]

/-- Distinct diagram colors, in the tuple order. -/
def separateColors : Fin 3 → Clr 2 := ![A,B,D]

theorem colors_injective : Function.Injective separateColors :=
  show ∀ i j, separateColors i = separateColors j → i = j by decide

theorem contacts (g : Grid (Fin n) (Fin n) (Fin 3)) :
    clean g separateColors := by
  intro e he
  have h := (mem_filter.mp he).2
  apply colors_injective.ne
  exact h.elim (fun h => h.1.ne) (fun h => h.1.ne.symm)

theorem actual (g h : Grid (Fin n) (Fin n) (Fin 3)) (ha : agrees g h separateColors)
    (p : Fin 3 → Prop) (hp : ¬∀ i, p i) (m : ℕ) :
    (start g separateColors).llt p m = (start h separateColors).llt p m := by
  let z (a : Clr 2) := ∃ i, p i ∧ separateColors i = a
  have he : z ∘ separateColors = p := by
    funext i
    exact propext ⟨fun ⟨j,hj,h⟩ => colors_injective h ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩
  rw [← he]
  exact ha z (fun hz => hp (he ▸ (show ∀ i, (z ∘ separateColors) i from fun _ => hz _))) _

end Four

end Collisions

end
end CommutingLifts
