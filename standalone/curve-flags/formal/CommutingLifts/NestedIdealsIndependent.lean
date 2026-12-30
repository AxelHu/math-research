module

public import CommutingLifts.NestedIdealsCandidates
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Linear independence of the new candidates

This is the independence step of the length induction in Section 4 of
the paper on generalized Haiman ideals. We prove linear independence
of the actual monomial candidates, with both the old position and the
shift allowed to vary. The theorem works over an arbitrary commutative
ring and includes a missing top column when T is empty.

The old triangular data are inputs. Existence and construction of
such data at every stage, the counting identity, and the Hilbert
scheme calculations are separate parts of the paper.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

namespace Stage

variable {J W : Type*} {B : Stage ι R J W}

abbrev Appended (B : Stage ι R J W) := Σ w : W, ↥(B.available w)

/-- The candidate indexed by c, evaluated on all allowed appended words. -/
def candidate (c : B.Candidate) (x : B.Appended) : XYRing ι R :=
  B.entry c.group (encode c 1) x.1 x.2.val

theorem entry_smul (c : B.Candidate) (a : R) (x : B.Appended) :
    B.entry c.group (encode c a) x.1 x.2.val = a • candidate c x := by
  rw [← IsScalarTower.algebraMap_smul (YRing ι R),algebraMap_eq,smul_eq_C_mul]
  unfold candidate entry encode shifted
  rw [Polynomial.eval_monomial,Polynomial.eval_monomial,← mul_assoc (C (C a)),
    ← map_mul,← mul_assoc (C a),C_mul_monomial,mul_one]

private theorem regroup [DecidableEq J] (S : Finset B.Candidate) (r : B.Candidate → R)
    (x : B.Appended) :
    ∑ p ∈ S.image Candidate.group, B.entry p (collect S r p) x.1 x.2.val =
      ∑ c ∈ S, r c • candidate c x := by
  have ht : ∀ c ∈ S, c.group ∈ S.image Candidate.group := fun c hc => mem_image_of_mem _ hc
  rw [← sum_fiberwise_of_maps_to (g := Candidate.group) ht]
  refine sum_congr rfl fun p _ => ?_
  rw [entry,collect,Polynomial.eval_finsetSum,shifted,map_sum,sum_mul]
  refine sum_congr (by ext; simp) fun c hc => ?_
  rw [← (mem_filter.mp hc).2]
  exact entry_smul c (r c) x

/-- Actual monomial columns, with the marked top restriction. -/
theorem candidates_independent [Fintype ι] [LinearOrder J] (hB : B.Triangular) :
    LinearIndependent R (candidate (B := B)) := by
  apply linearIndependent_iff'.mpr
  intro S r hr
  have hall : ∀ p ∈ S.image Candidate.group, collect S r p = 0 := by
    apply grouped_independence hB (fun p _ => collect_legal S r p)
    intro w i hi
    let x : B.Appended := ⟨w,⟨i,hi⟩⟩
    have he := congrFun hr x
    rw [Finset.sum_apply x S (fun c => r c • candidate c)] at he
    exact (regroup S r x).trans he
  intro c hc
  have he := recover S r hc
  rw [hall _ (mem_image_of_mem _ hc),Polynomial.coeff_zero] at he
  exact he.symm

end Stage
end
end CommutingLifts.NestedIdeals
