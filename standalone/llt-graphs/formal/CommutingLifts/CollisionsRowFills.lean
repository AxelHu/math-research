module
public import CommutingLifts.CollisionsRowDiagonals

/-!
# Binary fillings of two rows are precisely the allocations of the large letters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset Polynomial
open scoped Classical
universe u

namespace Rows
open Split Bridge

attribute [local instance high] regionEq

variable {V T : Type u} {C : Type*} [LinearOrder V] [LinearOrder T] [LinearOrder C]
    [Fintype V] [Fintype T] [Fintype C] {g : Grid V C T} {i : T} {s m n a b j : ℕ}

variable (H : Horizontal g) (d : Edge T)

namespace Pair


abbrev degree := (L H d).len + (R H d).len
abbrev cap := min (L H d).len (R H d).len
def mass := contact (L H d).start (R H d).start (L H d).len (R H d).len

omit [Fintype C] [Fintype T]

theorem card : Fintype.card (Cell g d) = degree H d := by
  rw [Fintype.card_congr (split H d).symm,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

def fill (j u : ℕ) : Cell g d → Fin 2 :=
  Sum.elim (binary (L H d).len u) (binary (R H d).len (j-u)) ∘ (split H d).symm

omit [Fintype V] in
theorem left_fill (j u : ℕ) :
    fill H d j u ∘ left H d = binary (L H d).len u := by
  funext i
  change Sum.elim _ _ ((split H d).symm (split H d (Sum.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype V] in
theorem right_fill (j u : ℕ) :
    fill H d j u ∘ right H d = binary (R H d).len (j-u) := by
  funext i
  change Sum.elim _ _ ((split H d).symm (split H d (Sum.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem frequencies (w : Cell g d → Fin 2) :
    freq w 1 = freq (w ∘ left H d) 1 + freq (w ∘ right H d) 1 :=
  decompose H d (fun i => @ite ℕ (w i = 1) (Classical.propDecidable _) 1 0)

def proper (g : Grid V C T) (d : Edge T) (j : ℕ) (w : Cell g d → Fin 2) :=
  g.legal w ∧ freq w 1 = j

theorem fill_ok (hj : j ≤ cap H d) (u : Fin (j+1)) : proper g d j (fill H d j u) := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hj
  rw [proper,legal H,frequencies H,left_fill,right_fill]
  exact ⟨⟨monotone _ _,monotone _ _⟩,by
    rw [binary_freq (by omega),binary_freq (by omega)]; omega⟩

omit [Fintype V] in
theorem recover (hj : j ≤ cap H d) {u v : Fin (j+1)} (h : fill H d j u = fill H d j v) :
    u = v := by
  have h₁ := hj.trans (min_le_left _ _)
  have he := congrArg (fun w => freq (w ∘ left H d) 1) h
  rw [left_fill,left_fill,binary_freq (by omega),binary_freq (by omega)] at he
  exact Fin.ext he

theorem every (w : Cell g d → Fin 2) (hw : proper g d j w) :
    ∃ u : Fin (j+1), fill H d j u = w := by
  have h := (legal H d w).mp hw.1
  have hm : freq (w ∘ left H d) 1 + freq (w ∘ right H d) 1 = j :=
    (frequencies H d w).symm.trans hw.2
  let u : Fin (j+1) := ⟨freq (w ∘ left H d) 1,by omega⟩
  have ha : fill H d j u ∘ left H d = w ∘ left H d := by
    rw [left_fill]
    exact (of_monotone h.1).symm
  have hb : fill H d j u ∘ right H d = w ∘ right H d := by
    rw [right_fill,show j-u.val = freq (w ∘ right H d) 1 by dsimp [u]; omega]
    exact (of_monotone h.2).symm
  refine ⟨u,funext fun i => ?_⟩
  rcases covers H d i with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact congrFun ha k
  exact congrFun hb k

end Pair
end Rows

end Collisions

end
end CommutingLifts
