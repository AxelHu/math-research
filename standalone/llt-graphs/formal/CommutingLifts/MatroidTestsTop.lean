module
public import CommutingLifts.MatroidTestsGrade

/-!
# The injection descends to every finite homogeneous cokernel
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Coordinate Chains Matrix Degree

namespace Flats

variable {s d : ℕ} {K I : Type*} [Field K] [LinearOrder I] [Fintype I]
    {P Q : Type*} [SemilatticeInf P] [OrderTop P] [SemilatticeInf Q] [OrderTop Q]
    (S : Slice K s d) (A : System K s I)
    (F : Flats s d P) (G : Flats s d Q)

variable (w : Part s → I → ℕ) (j : ℕ)

/-- This instance is scoped to avoid choosing the enumeration of
paths in other finite-poset packages. -/
scoped instance cellType (P : Type*) [PartialOrder P] [OrderTop P] [Fintype P] (n : ℕ) :
    Fintype (Cell P n) := by
  refine Fintype.ofInjective
    (fun l : Cell P n => fun i : Fin n => l.val[i.val]?) ?_
  intro a b h
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · exact congrFun h ⟨i,hi⟩
  · rw [List.getElem?_eq_none (a.prop.1.le.trans (le_of_not_gt hi)),
      List.getElem?_eq_none (b.prop.1.le.trans (le_of_not_gt hi))]

abbrev Top := F.Term w j K (d+1) ⧸ LinearMap.range (F.diff S A w j d)

def quotient : F.Term w j K (d+1) →ₗ[K] F.Top S A w j :=
  (LinearMap.range (F.diff S A w j d)).mkQ

theorem surj : Function.Surjective (F.quotient S A w j) := Submodule.mkQ_surjective _

variable (hw : A.Graded w) (h : F.Stronger G)

include hw h in
theorem chain_transfer (n : ℕ) (x : G.Term w j K n) :
    F.transfer S A G w j (n+1) (G.diff S A w j n x) =
      F.diff S A w j n (F.transfer S A G w j n x) := by
  apply F.put_inj S A w j
  rw [F.put_transfer S A G w j hw, ← G.lifts S A w j hw, ← F.lifts S A w j hw,
    F.put_transfer S A G w j hw]
  exact (F.comparison S A G h).chain n _

def inclusion (hw : A.Graded w) (h : F.Stronger G) :
    G.Top S A w j →ₗ[K] F.Top S A w j :=
  Submodule.mapQ _ _ (F.transfer S A G w j (d+1)) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(F.chain_transfer S A G w j hw h _ x).symm⟩)

theorem inclusion_class (x : G.Term w j K (d+1)) :
    F.inclusion S A G w j hw h (G.quotient S A w j x) =
      F.quotient S A w j (F.transfer S A G w j (d+1) x) := rfl

variable [Fintype P] [Fintype Q]

theorem injective : Function.Injective (F.inclusion S A G w j hw h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := G.surj S A w j x
  rw [F.inclusion_class S A G w j hw h, quotient, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨y,hy⟩ := hx
  obtain ⟨v,hv⟩ := F.reflects S A G h (G.put S A w j (d+1) a) (F.put S A w j d y)
    (by rw [← F.put_transfer S A G w j hw, F.lifts S A w j hw, hy])
  rw [quotient, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨G.get S A w j d v, by rw [← G.descends S A w j hw, ← hv, G.recover]⟩

end Flats

end MatroidTests

end
end CommutingLifts
