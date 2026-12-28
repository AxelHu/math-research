module
public import CommutingLifts.CollisionsRectCoord

/-!
# Horizontal and vertical inequalities are precisely the semistandard inequalities
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset MvPolynomial
open scoped Classical

namespace Rect
open Split Bridge Motion

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s : ℕ} {n : ℕ}
    {i : T}

attribute [local instance high] regionEq


theorem rows_adjacent {k : ℕ} (f : Fin k → Fin n)
    (h : ∀ i j : Fin k, j.val = i.val + 1 → f i ≤ f j) : Monotone f := by
  cases k with
  | zero => exact fun i => Fin.elim0 i
  | succ m => exact Fin.monotone_iff_le_succ.mpr fun i => h _ _ rfl

theorem cols_adjacent {k : ℕ} (f : Fin k → Fin n)
    (h : ∀ i j : Fin k, j.val = i.val + 1 → f i < f j) : StrictMono f := by
  cases k with
  | zero => exact fun i => Fin.elim0 i
  | succ m => exact Fin.strictMono_iff_lt_succ.mpr fun i => h _ _ rfl

variable (A : Piece g i)

omit [Fintype T] [Fintype V] [Fintype C] in
theorem vertical (u v : Cell A.height A.width) :
    g.Vert (A.pos u).val (A.pos v).val ↔
      u.2 = v.2 ∧ u.1.val = v.1.val + 1 := by
  rw [Grid.Vert,A.row,A.row]
  constructor
  · rintro ⟨he,hy⟩
    have hx := congrArg g.x he
    rw [A.col,A.col] at hx
    exact ⟨Fin.ext (by omega),by omega⟩
  · rintro ⟨he,hy⟩
    exact ⟨same_column (by rw [A.col,A.col,he]),by omega⟩

omit [Fintype T] [Fintype V] [Fintype C] in
theorem horizontal (u v : Cell A.height A.width) :
    g.Horiz (A.pos u).val (A.pos v).val ↔
      u.1 = v.1 ∧ v.2.val = u.2.val + 1 := by
  rw [Grid.Horiz,A.row,A.row,A.col,A.col]
  have he : g.tag (A.pos u).val = g.tag (A.pos v).val :=
    (show g.tag (A.pos u).val = i from (A.pos u).property).trans
      (show g.tag (A.pos v).val = i from (A.pos v).property).symm
  rw [and_iff_right he,Fin.ext_iff]
  omega

omit [Fintype T] [Fintype V] [Fintype C] in
theorem translate (w : g.Region (site i) → Fin n) : g.legal w ↔ Legal (w ∘ A.pos) := by
  constructor
  · rintro ⟨hv,hh⟩
    refine ⟨fun j => rows_adjacent _ (fun l k h =>
      hh _ _ ((horizontal A (j,l) (j,k)).mpr ⟨rfl,h⟩)),?_⟩
    exact fun j => cols_adjacent _ (fun l k h =>
      hv _ _ ((vertical A (k,j) (l,j)).mpr ⟨rfl,h⟩))
  · rintro ⟨hh,hv⟩
    constructor
    · intro u v
      obtain ⟨⟨a,j⟩,rfl⟩ := A.pos.surjective u
      obtain ⟨⟨b,k⟩,rfl⟩ := A.pos.surjective v
      rw [vertical A]
      change j = k ∧ a.val = b.val + 1 → _
      rintro ⟨rfl,h⟩
      exact hv j (show b < a by omega)
    · intro u v
      obtain ⟨⟨a,j⟩,rfl⟩ := A.pos.surjective u
      obtain ⟨⟨b,k⟩,rfl⟩ := A.pos.surjective v
      rw [horizontal A]
      change a = b ∧ k.val = j.val + 1 → _
      rintro ⟨rfl,h⟩
      exact hh a (show j ≤ k by omega)

end Rect

end Collisions

end
end CommutingLifts
