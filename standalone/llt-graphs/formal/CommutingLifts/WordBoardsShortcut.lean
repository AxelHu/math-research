module
public import CommutingLifts.WordBoardsStep

/-!
# Coefficient ideals enforce the graphic shortcut on all surviving labels
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open Polynomial ThreeLane.Step GraphicCuts

variable {V R S : Type*} [CommRing R] [CommRing S]

def tests (K : R[X]) (L : Square V) (A : V → R[X]) : Prop :=
  ∀ i j, Link K (A i) (A j) (L i j)

def attach (f : R →+* S) (x : S) (A : V → R[X]) (p : V) : Option V → S[X]
  | none => (A p).map f * (X - C x)
  | some i => (A i).map f

variable {f : R →+* S} {x : S} {K : R[X]} {A : V → R[X]} {p : V} {k : ℕ}
  {L : Square (Option V)}

theorem not_empty (h : lead f x k ≠ ⊤) : Nontrivial S := by
  by_contra! he
  have : reduce f x k 1 = 0 := killed (Subsingleton.elim _ _)
  exact h ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp this))

/-- A label attached to an earlier label by a single root factor can be
removed. This simultaneously handles all old edges and all shortcuts,
including repeated or coincident labels. -/
theorem eliminate (hK : K.Monic) (dK : K.natDegree = 2)
    (hx : eval x (K.map f) = 0) (hA : ∀ i, (A i).Monic) (hs : Sym L)
    (h : tests (K.map f) L (attach f x A p)) (hn : lead f x k ≠ ⊤) :
    legal L k ∧ tests (K.map (reduce f x k)) (project L k) (fun i => (A i).map (reduce f x k)) := by
  let _ := not_empty hn
  let _ := Ideal.Quotient.nontrivial_iff.mpr hn
  have lt := index_lt hn hK hx
  rw [dK] at lt
  have old (i j : V) := Link.down hK (hA i) (hA j)
    (show Link (K.map f) ((A i).map f) ((A j).map f) (L (some i) (some j)) from h (some i) (some j))
    (reduce f x k) rfl
  have inc (i : V) : Link (K.map f) ((A i).map f) ((A p).map f * (X - C x))
      (L none (some i)) := by rw [hs]; exact h (some i) none
  have out (i : V) : Link (K.map f) ((A p).map f * (X - C x)) ((A i).map f)
      (L none (some i)) := h none (some i)
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · refine ⟨fun _ => Nat.zero_le _,fun i j => ?_⟩
    rw [project, rest]
    rcases le_total (L (some i) (some j)) (L none (some i) + L none (some j) - 2*0) with e | e
    · rw [min_eq_left e]; exact old i j
    · rw [min_eq_right e, Nat.mul_zero, Nat.sub_zero]
      exact Link.down hK (hA i) (hA j) ((inc i).comp (out j)) _ rfl
  · have left (i : V) := incoming hK dK (hA i) (hA p) (inc i)
    have right (j : V) := outgoing hK dK hx (hA p) (hA j) (out j)
    refine ⟨fun i => (left i).1,fun i j => ?_⟩
    rw [project, rest]
    rcases le_total (L (some i) (some j)) (L none (some i) + L none (some j) - 2*1) with e | e
    · rw [min_eq_left e]; exact old i j
    · have := (left i).1
      have := (right j).1
      rw [min_eq_right e, show L none (some i) + L none (some j) - 2*1 =
          L none (some i) - 1 + (L none (some j) - 1) by omega]
      exact (left i).2.comp (right j).2

end WordBoards

end
end CommutingLifts
