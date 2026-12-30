module
public import CommutingLifts.WordBoardsInterpolation

/-!
# The defining ideal by monic remainders, with a uniform pair of nonnegative shifts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open Polynomial GraphicCuts GraphicCuts.Shift

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

def relations (K : R[X]) (t : Parents n) (d : Bounds (Labels n)) : Set (Form n R) :=
  let T := K.map (MvPolynomial.C : R →+* Form n R)
  let A := branch n t (MvPolynomial.X : Coordinates n → Form n R)
  {r | (∃ i, r = eval (MvPolynomial.X i) T) ∨
       ∃ i j k, r = ((T^(d j i).toNat * A j) %ₘ (T^(-d j i).toNat * A i)).coeff k}

abbrev rel (K : R[X]) (t : Parents n) (d : Bounds (Labels n)) : Ideal (Form n R) :=
  Ideal.span (relations K t d)

theorem rel_iff {K : R[X]} (hK : K.Monic) (t : Parents n) (d : Bounds (Labels n))
    (f : Form n R →+* S) :
    rel K t d ≤ RingHom.ker f ↔
      holds (K.map (f.comp MvPolynomial.C)) t d (f ∘ MvPolynomial.X) := by
  let T := K.map (MvPolynomial.C : R →+* Form n R)
  let A := branch n t (MvPolynomial.X : Coordinates n → Form n R)
  have root (i : Coordinates n) :
      eval ((f ∘ MvPolynomial.X) i) (K.map (f.comp MvPolynomial.C)) =
        f (eval (MvPolynomial.X i) T) := by
    rw [Function.comp_apply, ← Polynomial.map_map, eval_map, eval₂_at_apply]
  have edge (i j : Labels n) :
      (K.map (f.comp MvPolynomial.C))^(-d j i).toNat * branch n t (f ∘ MvPolynomial.X) i ∣
        (K.map (f.comp MvPolynomial.C))^(d j i).toNat * branch n t (f ∘ MvPolynomial.X) j ↔
      ∀ k, f (((T^(d j i).toNat * A j) %ₘ (T^(-d j i).toNat * A i)).coeff k) = 0 := by
    let P := T^(d j i).toNat * A j
    let Q := T^(-d j i).toNat * A i
    have hQ : Q.Monic := (((hK.map MvPolynomial.C).pow _).mul (branch_monic _ _ _ _))
    have aux : Q.map f ∣ P.map f ↔ ∀ k, f ((P %ₘ Q).coeff k) = 0 := by
      rw [← modByMonic_eq_zero_iff_dvd (hQ.map _), ← map_modByMonic _ hQ]
      constructor
      · intro e k
        rw [← coeff_map, e, coeff_zero]
      · intro e
        ext k
        rw [coeff_map, coeff_zero]
        exact e k
    simpa only [P,Q,T,A,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_map,branch_map] using aux
  rw [rel, Ideal.span_le]
  constructor
  · intro h
    refine ⟨fun i => ?_,fun i j => (edge i j).mpr (fun k => h (Or.inr ⟨i,j,k,rfl⟩))⟩
    rw [root]
    exact h (Or.inl ⟨i,rfl⟩)
  · rintro h r (⟨i,rfl⟩ | ⟨i,j,k,rfl⟩)
    · exact RingHom.mem_ker.mpr ((root i).symm.trans (h.1 i))
    · exact RingHom.mem_ker.mpr ((edge i j).mp (h.2 i j) k)

end WordBoards

end
end CommutingLifts
