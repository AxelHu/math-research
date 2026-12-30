module
public import CommutingLifts.SelectionExtend
public import CommutingLifts.SelectionProbe

/-!
# The triangular system and its empty selection
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial

variable {n l d e : ℕ}

variable {R : Type*} [CommRing R]

/-- The induction invariant only needs a single distinguished coefficient
equal to one and zeros at every other position of at least the same level. -/
structure Pivot (x : Powers n) (w : Word n l) (T : Table n l R) : Prop where
  realized : Realized T
  graded : Graded (weight x) (score x w) T
  unit : (T x w).coeff (root x w) = 1
  earlier : ∀ y v, level x w ≤ level y v → T y v ≠ 0 → y = x ∧ v = w

abbrev System (n l : ℕ) (R : Type*) [CommRing R] := Powers n → Word n l → Table n l R

def Triangular (B : System n l R) : Prop := ∀ x w, Pivot x w (B x w)

theorem Pivot.ne_zero [Nontrivial R] {x : Powers n} {w : Word n l} {T : Table n l R}
    (h : Pivot x w T) : T x w ≠ 0 := by
  intro hz
  have hc := h.unit
  simp [hz] at hc

def mapSystem {S : Type*} [CommRing S] (f : R →+* S) (B : System n l R) : System n l S :=
  fun x w => changeRing f (B x w)

theorem Triangular.change {B : System n l R} (h : Triangular B) {S : Type*} [CommRing S]
    (f : R →+* S) : Triangular (mapSystem f B) := by
  intro x w
  refine ⟨(h x w).realized.change f, (h x w).graded.change f, ?_, ?_⟩
  · simp [mapSystem, changeRing, coeff_map, (h x w).unit]
  · intro y v hle hne
    apply (h x w).earlier y v hle
    intro hz
    exact hne (by simp [mapSystem, changeRing, hz])

private theorem score_empty (x : Powers n) (w : Word n 0) : score x w = 0 := by
  have h (i : Fin n) : priority w i = 0 := Nat.eq_zero_of_le_zero (priority_le w i)
  simp [score, edge, h]

private theorem root_empty (x : Powers n) (w : Word n 0) : root x w = 0 := by
  have h := hit_count x w
  rw [score_empty, card_eq_zero] at h
  rw [root, h, sum_empty]

theorem empty_system (n : ℕ) (R : Type*) [CommRing R] : ∃ B : System n 0 R, Triangular B := by
  let B : System n 0 R :=
    fun x _ => atom (Finsupp.equivFunOnFinite.symm x) 0 0 0 1
  have hb (x y : Powers n) (v w : Word n 0) :
      B x w y v = if y = x then 1 else 0 := by
    simp [B, atom, exponents, monomial_zero']
  refine ⟨B, fun x w => ⟨.term .., ?_, ?_, ?_⟩⟩
  · constructor
    · intro y v hy
      rw [hb x y v w, ite_eq_right (by rintro rfl; contradiction : y ≠ x)]
    · intro y v
      rw [hb x y v w, score_empty]
      split
      · simpa using isHomogeneous_C (Fin n) (1 : R)
      · exact isHomogeneous_zero ..
  · simp [hb, root_empty]
  · intro y v _ hne
    rw [hb x y v w] at hne
    have hy : y = x := by by_contra h; rw [ite_eq_right h] at hne; contradiction
    exact ⟨hy, Function.Embedding.ext fun i => Fin.elim0 i⟩

end Plane

end
end CommutingLifts
