module
public import CommutingLifts.SelectionMerge

/-!
# Evaluations on selections as sums of elementary columns
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial

variable {n l d e : ℕ}

variable {R : Type*} [CommRing R]

/-- The evaluations of a single monomial with coefficient c. -/
def atom (a r : YExp n) (b s : YExp l) (c : R) : Table n l R :=
  fun x w =>
    if x = (exponents a b w : Powers n) then monomial (exponents r s w) c else 0

/-- Polynomial evaluation means a finite sum of monomial evaluations. -/
inductive Realized : Table n l R → Prop where
  | zero : Realized 0
  | term (a r : YExp n) (b s : YExp l) (c : R) : Realized (atom a r b s c)
  | add {P Q} (hP : Realized P) (hQ : Realized Q) : Realized (P + Q)

theorem collapse_atom (d : ℕ) (x : Powers n) (w : Word n l) (i j : Fin n)
    (a r : YExp n) (b s : YExp l) (c : R) :
    collapse d (atom a r b s c) x w i j =
      if (exponents a b w : Powers n) ∈ (compositions n d).filter fun y => Merge x y i j
      then monomial (Finsupp.mapDomain (fuse i j) (exponents r s w)) c else 0 := by
  simp only [collapse, atom, apply_ite (rename _), rename_monomial, map_zero, sum_ite_eq']

theorem Realized.compatible {T : Table n l R} (ht : Realized T) (d : ℕ) : Compatible d T := by
  induction ht with
  | zero => intro x w i j _; simp [collapse]
  | add _ _ hp hq => exact hp.add hq
  | term a r b s c =>
    intro x w i j hij
    rw [collapse_atom, collapse_atom, exponents_fuse r s w i j]
    simp only [merge_membership (d := d) hij x (exponents_fuse a b w i j)]

theorem Realized.sum {α : Type*} (s : Finset α) (f : α → Table n l R)
    (h : ∀ i ∈ s, Realized (f i)) : Realized (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Realized.smul {T : Table n l R} (h : Realized T) (c : R) : Realized (c • T) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | add _ _ hp hq => rw [smul_add]; exact hp.add hq
  | term a r b s t =>
    have he : c • atom a r b s t = atom a r b s (c * t) := by
      funext x w
      simp only [Pi.smul_apply, atom]
      split <;> simp [smul_monomial]
    rw [he]; exact .term ..

/-- Extension of coefficients on the value rings. -/
def changeRing {S : Type*} [CommRing S] (f : R →+* S) (T : Table n l R) : Table n l S :=
  fun x w => MvPolynomial.map f (T x w)

theorem Realized.change {T : Table n l R} (h : Realized T) {S : Type*} [CommRing S]
    (f : R →+* S) : Realized (changeRing f T) := by
  induction h with
  | zero =>
    have he : changeRing f (0 : Table n l R) = 0 := by funext x w; simp [changeRing]
    rw [he]; exact .zero
  | @add P Q _ _ hp hq =>
    have he : changeRing f (P+Q) = changeRing f P + changeRing f Q := by
      funext x w; simp [changeRing]
    rw [he]; exact hp.add hq
  | term a r b s t =>
    have he : changeRing f (atom a r b s t) = atom a r b s (f t) := by
      funext x w; simp only [atom, changeRing]; split <;> simp
    rw [he]; exact .term ..

theorem Graded.change {T : Table n l R} (h : Graded d e T) {S : Type*} [CommRing S]
    (f : R →+* S) : Graded d e (changeRing f T) := by
  constructor
  · intro x w hx
    rw [changeRing, h.vanish x w hx, map_zero]
  · intro x w; exact (h.homogeneous x w).map f

end Plane

end
end CommutingLifts
