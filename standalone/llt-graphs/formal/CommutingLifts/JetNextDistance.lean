module
public import CommutingLifts.JetNextPieri
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Graph distance, directed reachability and sinks of the Pieri slice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetNext

open Finset
open scoped Classical

namespace Pieri
variable {I : Type*} [Fintype I]
variable {a x y s : I → ℕ} {i j : I}

inductive Path (s x : I → ℕ) : (I → ℕ) → ℕ → Prop
  | nil : bounded s x → Path s x x 0
  | snoc {v w : I → ℕ} {n : ℕ} {i j : I} :
      Path s x v n → Step v w i j → bounded s w → Path s x w (n+1)

theorem Path.lower {n : ℕ} (h : Path s a x n) : dist a x ≤ n := by
  induction h with
  | nil => simp [dist]
  | snoc _ h _ ih => exact (h.length _).trans (Nat.add_le_add_right ih 1)

theorem shortest (ba : bounded s a) (bx : bounded s x) (eq : size x = size a) :
    Path s a x (dist a x) := by
  suffices aux : ∀ k, ∀ u, bounded s u → size u = size a → dist a u = k →
      Path s a u k by exact aux _ x bx eq rfl
  intro k
  induction k with
  | zero =>
    intro u hu he hk
    by_cases h : u = a
    · subst u
      exact Path.nil ba
    obtain ⟨_,_,_,_,_,e⟩ := retreat ba hu h he
    omega
  | succ n ih =>
    intro u hu he hk
    have ne : u ≠ a := by
      intro e
      subst u
      simp [dist] at hk
    obtain ⟨v,i,j,step,hv,e⟩ := retreat ba hu ne he
    have h := ih v hv (step.preserves.symm.trans he) (by omega)
    exact Path.snoc h step hu

def Sink (s a x : I → ℕ) : Prop :=
  ∀ y i j, Step x y i j → bounded s y → dist a y ≠ dist a x + 1

omit [Fintype I] in
lemma send (bx : bounded s x) (ne : i ≠ j)
    (donor : 0 < x i) (room : x j < s j) :
    ∃ y, Step x y i j ∧ bounded s y := by
  let y := fun k => if k = i then x i - 1 else if k = j then x j + 1 else x k
  have left : y i = x i - 1 := by simp [y]
  have right : y j = x j + 1 := by simp [y, ne.symm]
  refine ⟨y, ⟨ne, by omega, right, ?_⟩, ?_⟩
  · intro k ni nj
    simp [y, ni, nj]
  · intro k
    by_cases e : k = i
    · subst k
      rw [left]
      exact (Nat.sub_le _ _).trans (bx _)
    by_cases f : k = j
    · subst k
      exact right.le.trans room
    simpa [y,e,f] using bx k

theorem sink_iff (bx : bounded s x) :
    Sink s a x ↔ ∀ i j, i ≠ j → 0 < x i → x i ≤ a i → a j ≤ x j → x j = s j := by
  constructor
  · intro sn i j ne pos le room
    by_contra h
    obtain ⟨y,step,by'⟩ := send bx ne pos (lt_of_le_of_ne (bx j) h)
    exact sn y i j step by' ((step.rising a).mpr ⟨le, room⟩)
  · intro h y i j step by' e
    obtain ⟨le, room⟩ := (step.rising a).mp e
    have e := h i j step.ne (by have := step.lose; omega) le room
    have := by' j
    have := step.gain
    omega

theorem stable_sink (bx : bounded s x) (z : I) (az : a z = 0)
    (reserve : size x ≤ s z) :
    Sink s a x ↔ ∀ i, 0 < x i → a i < x i := by
  rw [sink_iff bx]
  constructor
  · intro h i pos
    by_contra! le
    have ne : i ≠ z := by rintro rfl; omega
    have e := h i z ne pos le (by omega)
    have sub : ({i,z} : Finset I) ⊆ univ := subset_univ _
    have lt : x i + x z ≤ size x := by
      unfold size
      rw [← sum_pair (f := x) ne]
      exact sum_le_sum_of_subset sub
    omega
  · intro h i j _ pos le
    exact False.elim (not_lt_of_ge le (h i pos))
end Pieri

end JetNext

end
end CommutingLifts
