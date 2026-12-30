module
public import CommutingLifts.SelectionImage

/-!
# A direct extension of columns without translating the points
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial

variable {n l d e : ℕ}

variable {R : Type*} [CommRing R]

open Fin.Embedding

/-- Removing the contribution of a prospective last selected point. -/
def lowerAt (y : Powers n) (i : Fin n) (a : ℕ) : Powers n :=
  fun j => y j - if j = i then a else 0

@[simp] theorem lower_raise (x : Powers n) (i : Fin n) (a : ℕ) :
    lowerAt (raiseAt x i a) i a = x := by
  funext j
  simp [lowerAt, raiseAt]

theorem raise_lower {y : Powers n} {i : Fin n} {a : ℕ} (h : a ≤ y i) :
    raiseAt (lowerAt y i a) i a = y := by
  funext j
  by_cases hj : j = i
  · subst j; simp [raiseAt, lowerAt, Nat.sub_add_cancel h]
  · simp [raiseAt, lowerAt, hj]

/-- Multiply by a power of each coordinate of the new point and by a
monomial in the original y variables. -/
def extendTable (T : Table n l R) (a s : ℕ) (m : YExp n) : Table n (l+1) R :=
  fun y v =>
    let i := v (Fin.last l)
    if a ≤ y i then T (lowerAt y i a) (init v) * X i ^ s * monomial m 1 else 0

def appendExp (b : YExp l) (a : ℕ) : YExp (l+1) :=
  Finsupp.mapDomain Fin.castSucc b + Finsupp.single (Fin.last l) a

theorem exponents_append (z : YExp n) (b : YExp l) (a : ℕ) (v : Word n (l+1)) :
    exponents z (appendExp b a) v =
      exponents z b (init v) + Finsupp.single (v (Fin.last l)) a := by
  simp only [exponents, appendExp, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp,
    Finsupp.mapDomain_single, add_assoc]
  rfl

theorem raise_exp (z : YExp n) (i : Fin n) (a : ℕ) :
    ((z + Finsupp.single i a : YExp n) : Powers n) = raiseAt z i a := by
  funext j
  simp [Finsupp.single_apply, raiseAt, eq_comm]

theorem extend_atom (z r : YExp n) (b q : YExp l) (t : R) (a s : ℕ) (m : YExp n) :
    extendTable (atom z r b q t) a s m =
      atom z (r + m) (appendExp b a) (appendExp q s) t := by
  funext y v
  simp only [extendTable, atom, exponents_append, raise_exp]
  let i := v (Fin.last l)
  by_cases he : y = raiseAt (exponents z b (init v)) i a
  · subst y
    simp only [i, raise_here, Nat.le_add_left, lower_raise, ite_true, X_pow_eq_monomial,
      monomial_mul_monomial, mul_one]
    unfold exponents
    rw [show ∀ (u v : YExp n), r + u + v + m = r + m + u + v by
      intro u v; ac_rfl]
  · rw [ite_eq_right he]
    split
    next h =>
      rw [ite_eq_right (show lowerAt y i a ≠ exponents z b (init v) from
        fun e => he ((raise_lower h).symm.trans (congrArg (fun x => raiseAt x i a) e)))]
      simp
    next => rfl

theorem Realized.extend {T : Table n l R} (ht : Realized T) (a s : ℕ) (m : YExp n) :
    Realized (extendTable T a s m) := by
  induction ht with
  | zero =>
    have he : extendTable (0 : Table n l R) a s m = 0 := by
      funext y v; simp [extendTable]
    rw [he]; exact .zero
  | @add P Q _ _ hp hq =>
    have he : extendTable (P+Q) a s m = extendTable P a s m + extendTable Q a s m := by
      funext y v; simp only [extendTable, Pi.add_apply]; split <;> simp [add_mul]
    rw [he]; exact hp.add hq
  | term z r b q t => rw [extend_atom]; exact .term ..

theorem Graded.extend {T : Table n l R} (ht : Graded d e T) (a s : ℕ) (m : YExp n) :
    Graded (d+a) (e+s+Finsupp.degree m) (extendTable T a s m) := by
  constructor
  · intro y v hy
    simp only [extendTable]
    split
    next h =>
      have hw := weight_raise (lowerAt y (v (Fin.last l)) a) (v (Fin.last l)) a
      rw [raise_lower h] at hw
      rw [ht.vanish _ _ (by omega)]
      simp
    next => rfl
  · intro y v
    simp only [extendTable]
    split
    next =>
      have hs : IsHomogeneous (X (v (Fin.last l)) ^ s : YPoly n R) s := by
        simpa only [one_mul] using (isHomogeneous_X R (v (Fin.last l))).pow s
      exact ((ht.homogeneous _ _).mul hs).mul (isHomogeneous_monomial 1 rfl)
    next => exact isHomogeneous_zero ..

end Plane

end
end CommutingLifts
