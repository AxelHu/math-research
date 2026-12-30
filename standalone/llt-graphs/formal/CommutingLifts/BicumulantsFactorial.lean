module
public import CommutingLifts.BicumulantsFibreTrace
public import CommutingLifts.BicumulantsTensor

/-!
# A single numerical factorial theorem suffices on every disjoint union
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Fibres Matrix

/-- The numerical n! input in monomial coordinates. A square minor of
the coefficient pairing, of size the number of permutations. -/
def HasFactorial (K : Type*) [Field K] {X : Type*} [Fintype X] (e : X → Bi) : Prop :=
  ∃ r c : Perm X → X → Bi,
    Matrix.det (.of fun i j => (apolar e (r i) (c j) : K)) ≠ 0

namespace Packed
variable {B G K : Type*} [Fintype B] [Fintype G] [Field K] (D : Packed B G)

omit [Fintype B] [Fintype G] in
theorem piece_injective (g : G) : Function.Injective (D.inside g) := by
  intro a b he
  exact Subtype.ext (D.unique (a.property.trans b.property.symm) he)

omit [Fintype B] [Fintype G] in
theorem piece_lower (g : G) (i : Piece D.tag g) (a) (h : a ≤ D.inside g i) :
    ∃ j, D.inside g j = a := by
  obtain ⟨j,hj,ha⟩ := D.lower i.val a h
  exact ⟨⟨j,hj.trans i.property⟩,ha⟩

def complete (K : Type*) [Field K] : Prop :=
  ∃ u v : Perm B → Word B G, Matrix.det
    (.of fun i j => (D.blank.top (u i) (v j) : K)) ≠ 0

abbrev Table := ∀ g, Perm (Piece D.tag g) → Piece D.tag g → Bi

def fill (r : D.Table) (a : Allocation D.tag × Internal D.tag) : Word B G :=
  D.assign a.1 fun g => r g (a.2 g)

def atom (K : Type*) [Field K] (r c : D.Table) (g : G) :
    Matrix (Perm (Piece D.tag g)) (Perm (Piece D.tag g)) K :=
  .of fun i j => (apolar (D.inside g) (r g i) (c g j) : K)


theorem same_det {I K : Type*} [Field K] {A : Matrix I I K}
    {d₁ d₂ : DecidableEq I} {f₁ f₂ : Fintype I}
    (h : @Matrix.det I d₁ f₁ K _ A ≠ 0) : @Matrix.det I d₂ f₂ K _ A ≠ 0 := by
  rw [Subsingleton.elim d₂ d₁,Subsingleton.elim f₂ f₁]
  exact h

theorem split_matrix (r c : D.Table) :
    (.of fun i j => (D.blank.top (D.fill r i) (D.fill c j) : K)) =
      Square.copies (fun a => ((Perm.sign (place D.tag a) : ℤ) : K))
        (Square.tensor (D.atom K r c)) := by
  ext ⟨a,σ⟩ ⟨b,τ⟩
  rw [of_apply,Square.copies,of_apply]
  dsimp only
  split
  · subst b
    rw [fill,fill,D.same,Int.cast_mul,Int.cast_prod,Square.tensor,of_apply]
    rfl
  · rename_i hn
    have he : (D.fill c (b,τ)).whereTo ≠ (D.fill r (a,σ)).whereTo :=
      fun h => hn (Subtype.ext h.symm)
    rw [Board.top,ite_eq_right he,Int.cast_zero]

theorem exhaust (h : ∀ g, HasFactorial K (D.inside g)) : D.complete K := by
  unfold HasFactorial at h
  choose r c hrc using h
  have he := Square.tensor_invertible (D.atom K r c) (fun g => same_det (hrc g))
  have hc : (Square.copies (fun a => ((Perm.sign (place D.tag a) : ℤ) : K))
      (Square.tensor (D.atom K r c))).det ≠ 0 := same_det (Square.copies_invertible
    (fun a => ((Perm.sign (place D.tag a) : ℤ) : K)) _ (by
      intro i
      exact IsUnit.ne_zero ((Perm.sign (place D.tag i)).isUnit.map (Int.castRingHom K))) (same_det he))
  rw [← D.split_matrix] at hc
  let e := coordinates D.tag
  refine ⟨(D.fill r) ∘ e.symm,(D.fill c) ∘ e.symm,?_⟩
  have hdet := (Matrix.det_submatrix_equiv_self e.symm _).trans_ne hc
  exact hdet

end Packed

end Bicumulants

end
end CommutingLifts
