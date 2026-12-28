module
public import CommutingLifts.CumulantsTable

/-!
# Canonical first column and adjacent labels for sign reversal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

variable (A : Board a τ)

def Bad := ∃ j i, 0 < A.2.cell i j ∧ j < A.1 i

/-- First offending column, and the largest label of a row meeting it.
The other row carries the preceding label. -/
structure Pick (j i u : Fin n) : Prop where
  pos : 0 < A.2.cell i j
  high : j < A.1 i
  prev : (A.1 u).val + 1 = (A.1 i).val
  first : ∀ b r, b < j → 0 < A.2.cell r b → A.1 r ≤ b
  last : ∀ r, 0 < A.2.cell r j → A.1 r ≤ A.1 i

theorem pick (h : Bad A) : ∃ j i u, Pick A j i u := by
  let s := univ.filter fun j => ∃ i, 0 < A.2.cell i j ∧ j < A.1 i
  obtain ⟨j,hj,hmin⟩ := exists_min_image s id (by
    obtain ⟨j,hj⟩ := h
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  obtain ⟨k,hk,hk'⟩ := (mem_filter.mp hj).2
  let t := univ.filter fun i => 0 < A.2.cell i j
  obtain ⟨i,hi,hmax⟩ := exists_max_image t A.1 ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  have hlt := hk'.trans_le (hmax k (mem_filter.mpr ⟨mem_univ _,hk⟩))
  let z := (⟨(A.1 i).val-1,by omega⟩ : Fin n)
  refine ⟨j,i,A.1.symm z,(mem_filter.mp hi).2,hlt,?_,?_,?_⟩
  · rw [Equiv.apply_symm_apply]
    dsimp [z]
    omega
  · intro b r hb hr
    by_contra! he
    exact hb.not_ge (hmin b (mem_filter.mpr ⟨mem_univ _,r,hr,he⟩))
  · exact fun r hr => hmax _ (mem_filter.mpr ⟨mem_univ _,hr⟩)

namespace Pick
variable {A} {j i u k l v : Fin n} (p : Pick A j i u)

include p

theorem ne : i ≠ u := by
  have h := p.prev
  rintro rfl
  omega

theorem lower : j ≤ A.1 u := by
  have h := p.prev
  have := p.high
  omega

theorem bad : Bad A := ⟨j,i,p.pos,p.high⟩

theorem unique (q : Pick A k l v) : j = k ∧ i = l ∧ u = v := by
  have ej : j = k := le_antisymm
    (le_of_not_gt fun h => q.high.not_ge (p.first k l h q.pos))
    (le_of_not_gt fun h => p.high.not_ge (q.first j i h p.pos))
  subst k
  have ei : i = l := A.1.injective (le_antisymm (q.last i p.pos) (p.last l q.pos))
  subst l
  have e := p.prev
  have f := q.prev
  exact ⟨rfl,rfl,A.1.injective (Fin.ext (by omega))⟩

end Pick
end Alternant

end Cumulants

end
end CommutingLifts
