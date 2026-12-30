module
public import CommutingLifts.Selection

/-!
# Removing either endpoint of a selection
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset
open Fin.Embedding

variable {n l d e : ℕ}

/-- The letters not yet used. -/
def free (w : Word n l) : Finset (Fin n) := univ.filter fun i => priority w i = 0

@[simp] theorem mem_free {w : Word n l} {i : Fin n} :
    i ∈ free w ↔ i ∉ Set.range w := by
  simp [free, priority_unused]

theorem last_free (w : Word n (l+1)) : w (Fin.last l) ∈ free (init w) := by
  rw [mem_free]
  rintro ⟨j, hj⟩
  have h : j.castSucc = Fin.last l := w.injective hj
  exact Fin.castSucc_ne_last j h

theorem first_free (w : Word n (l+1)) : w 0 ∈ free (tail w) := by
  rw [mem_free]
  rintro ⟨j, hj⟩
  exact Fin.succ_ne_zero j (w.injective hj)

def byLast (n l : ℕ) : (Σ w : Word n l, ↥(free w)) ≃ Word n (l+1) where
  toFun p := snoc p.1 (mem_free.mp p.2.property)
  invFun w := ⟨init w, w (Fin.last l), last_free w⟩
  left_inv := by
    rintro ⟨w, i, hi⟩
    dsimp only
    apply Sigma.ext (init_snoc w (mem_free.mp hi))
    exact Subtype.heq_iff_coe_eq (by dsimp only; rw [init_snoc]; simp) |>.mpr snoc_last
  right_inv w := by
    apply Function.Embedding.ext
    intro j
    dsimp only
    induction j using Fin.lastCases with
    | last => exact snoc_last
    | cast j => exact snoc_castSucc

def byFirst (n l : ℕ) : (Σ w : Word n l, ↥(free w)) ≃ Word n (l+1) where
  toFun p := Fin.Embedding.cons p.1 (mem_free.mp p.2.property)
  invFun w := ⟨tail w, w 0, first_free w⟩
  left_inv := by
    rintro ⟨w, i, hi⟩
    rfl
  right_inv w := by
    ext j
    induction j using Fin.cases with
    | zero => rfl
    | succ j => rfl

end Plane

end
end CommutingLifts
