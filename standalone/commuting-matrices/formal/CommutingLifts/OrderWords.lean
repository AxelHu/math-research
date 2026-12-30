module
public import CommutingLifts.MinorSpan
public import CommutingLifts.CommutingTriple

/-!
# Ordering arbitrary words with a divided error
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {I : Ideal R} {P Q Y Z Y' Z' E : Matrix ι ι R} {p : R}

omit [DecidableEq ι] in
theorem Related.symm {A B : Matrix ι ι R} (h : Related Q p I A B) : Related Q p I B A := by
  obtain ⟨F,hf,h⟩ := h
  refine ⟨-F, fun i j => I.neg_mem (hf i j), ?_⟩
  rw [h, smul_neg, add_neg_cancel_right]

theorem order_two (h : Related Q p I (Y * Z) (Z * Y))
    (hY : Q * Y = Y' * Q) (hZ : Q * Z = Z' * Q)
    {U : Matrix ι ι R} (hu : U ∈ Submonoid.closure ({Y,Z} : Set (Matrix ι ι R))) :
    ∃ a : Exp₂, Related Q p I U (ordered Y Z a) := by
  induction hu using Submonoid.closure_induction_left with
  | one =>
    refine ⟨(0,0), ?_⟩
    simp only [ordered, pow_zero, Matrix.one_mul]
    exact .refl _
  | mul_left A ha _ _ ih =>
    obtain ⟨⟨a,b⟩,hi⟩ := ih
    rcases Set.mem_insert_iff.mp ha with ha | ha
    · subst A
      refine ⟨(a+1,b), ?_⟩
      simpa only [ordered, pow_succ', Matrix.mul_assoc] using hi.left hY
    · have he : A = Z := ha
      subst A
      refine ⟨(a,b+1), (hi.left hZ).trans ?_⟩
      simpa only [ordered, pow_succ', Matrix.mul_assoc] using (h.symm.move hY a).right (Z ^ b)

def wordSet (Q : Matrix ι ι R) (p : R) (I : Ideal R) (Y Z : Matrix ι ι R) :=
  {B : Matrix ι ι R | (∃ a, B = Q * ordered Y Z a) ∨
    (∃ D : Matrix ι ι R, (∀ i j, D i j ∈ I) ∧ B = p • D)}

theorem word_span (h : Related Q p I (Y * Z) (Z * Y))
    (hY : Q * Y = Y' * Q) (hZ : Q * Z = Z' * Q) {U : Matrix ι ι R}
    (hu : U ∈ Algebra.adjoin R ({Y,Z} : Set (Matrix ι ι R))) :
    Q * U ∈ Submodule.span R (wordSet Q p I Y Z) := by
  change U ∈ (Algebra.adjoin R _).toSubmodule at hu
  rw [Algebra.adjoin_eq_span] at hu
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨a,D,hd,he⟩ := order_two h hY hZ hx
    rw [he]
    exact Submodule.add_mem _ (Submodule.subset_span (.inl ⟨a,rfl⟩))
      (Submodule.subset_span (.inr ⟨D,hd,rfl⟩))
  | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
  | smul a _ _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ a hx

end Plane

end
end CommutingLifts
