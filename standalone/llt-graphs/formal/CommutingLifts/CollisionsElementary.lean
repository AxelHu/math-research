module
public import CommutingLifts.CollisionsTallyTerms
public import CommutingLifts.CollisionsRectWords

/-!
# Elementary chains are single-column Schur polynomials, including short alphabets
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Equiv Finset MvPolynomial
open scoped Classical

namespace Four

variable {R : Type*} [CommRing R] {n b : ℕ}

abbrev letters (R : Type*) [CommRing R] (n : ℕ) : Fin n → MvPolynomial (Fin n) R :=
  MvPolynomial.X


/-- A diagram with h nonzero rows, taken to be zero on a shorter alphabet. -/
def lit (R : Type*) [CommRing R] (h : ℕ) (a : Fin n → ℕ) :=
  if h ≤ n then schurPoly R a else 0

def column (R : Type*) [CommRing R] (b n : ℕ) := lit R b (Rect.rectangle b 1 n)

theorem column_eq : column R b n = MvPolynomial.map (Int.castRingHom R) (Rect.poly b 1 n) := by
  rw [column,lit]
  split
  · rename_i h
    rw [Rect.poly_eq h,schurPoly,schurPoly,MvPolynomial.map_map]
    exact congrArg (fun f : ℤ →+* R => MvPolynomial.map f _) (Subsingleton.elim _ _)
  · rename_i h
    rw [(Rect.poly_zero (lt_of_not_ge h)).resolve_right one_ne_zero,map_zero]

theorem column_words :
    column R b n = tally (letters R n) (fun u : Fin b → Fin n =>
      if StrictAnti u then 1 else 0) := by
  rw [column_eq,Rect.enumerate_legal,enumerate,map_sum]
  let e := (Equiv.prodUnique (Fin b) (Fin 1)).trans Fin.revPerm
  have he (u : Fin b → Fin n) : Rect.Legal (u ∘ e) ↔ StrictAnti u := by
    constructor
    · intro hu i j h
      have ht := hu.2 0 (Fin.rev_lt_rev.mpr h)
      simpa only [e,Function.comp_apply,Equiv.trans_apply,Equiv.prodUnique_apply,
        Fin.revPerm_apply,Fin.rev_rev] using ht
    · intro hu
      constructor
      · intro i j k _
        exact le_of_eq (congrArg (fun t => u (e (i,t))) (Subsingleton.elim j k))
      · intro k i j h
        exact hu (Fin.rev_lt_rev.mpr h)
  let w : (Rect.Cell b 1 → Fin n) → MvPolynomial (Fin n) R :=
    fun v => if Rect.Legal v then 1 else 0
  trans tally (letters R n) w
  · apply sum_congr (univ_eq _ _)
    intro u _
    simp only [as_powers,letters,w]
    split <;> simp
  rw [reindex _ e]
  simp only [w,he]

theorem e1 :
    first (letters R n) = column R 1 n := by
  have h (u : Fin 1 → Fin n) : StrictAnti u :=
    fun i j hij => (hij.ne (Subsingleton.elim i j)).elim
  rw [column_words]
  simp only [ite_eq_left (h _),unweighted,pow_one]

theorem e2 :
    second (letters R n) = column R 2 n := by
  rw [column_words,← tally_second]
  apply congrArg (tally _)
  funext u
  have he : StrictAnti u ↔ u 0 > u 1 := by
    rw [Fin.strictAnti_iff_succ_lt,Unique.forall_iff]
    rfl
  simp only [he,inversion]

theorem e3 :
    third (letters R n) = column R 3 n := by
  rw [column_words,← tally_third]
  apply congrArg (tally _)
  funext u
  have he : StrictAnti u ↔ u 0 > u 1 ∧ u 1 > u 2 := by
    rw [Fin.strictAnti_iff_succ_lt,Fin.forall_fin_two]
    rfl
  simp only [he,inversion]
  split_ifs <;> simp_all

theorem e4 :
    fourth (letters R n) = column R 4 n := by
  rw [column_words,fourth]
  apply congrArg (tally _)
  funext u
  have he : StrictAnti u ↔ u 0 > u 1 ∧ u 1 > u 2 ∧ u 2 > u 3 := by
    rw [Fin.strictAnti_iff_succ_lt,Fin.forall_fin_succ,Fin.forall_fin_two]
    rfl
  simp only [he,inversion]
  split_ifs <;> simp_all

end Four

end Collisions

end
end CommutingLifts
