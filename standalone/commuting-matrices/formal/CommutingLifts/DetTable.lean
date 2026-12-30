module
public import CommutingLifts.PermutationEntry

/-!
# The plane alternant on the identity graph
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial
open Equiv (Perm)

variable {n : ℕ}

/-- One term of a two-dimensional alternant. -/
def block (z : ListExp n) (s : ℤ) (x : Powers n) : YPoly n ℤ :=
  if x = (horiz z : Powers n) then monomial (vert z) s else 0

/-- The alternant on the identity component and zero elsewhere. -/
def detTable (f : ListExp n) : Table n n ℤ :=
  fun x w => if w = (1 : Permutation n).toEmbedding then
    ∑ π : Permutation n, block (f ∘ π) (Perm.sign π : ℤ) x else 0

theorem detTable_graded (f : ListExp n) :
    Graded (Finsupp.degree (horiz f)) (Finsupp.degree (vert f)) (detTable f) := by
  have hx (π : Permutation n) : weight (horiz (f ∘ π)) = Finsupp.degree (horiz f) := by
    rw [weight, Finsupp.degree_eq_sum]
    exact Equiv.sum_comp π (fun i => (f i).1)
  have hy (π : Permutation n) :
      Finsupp.degree (vert (f ∘ π)) = Finsupp.degree (vert f) := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    exact Equiv.sum_comp π (fun i => (f i).2)
  constructor
  · intro x w h
    unfold detTable
    split
    · refine sum_eq_zero fun π _ => ?_
      unfold block
      split
      next he => exact (h (he.symm ▸ hx π)).elim
      rfl
    · rfl
  · intro x w
    unfold detTable
    split
    · refine IsHomogeneous.sum _ _ _ fun π _ => ?_
      unfold block
      split
      · exact isHomogeneous_monomial _ (hy π)
      · exact isHomogeneous_zero ..
    · exact isHomogeneous_zero ..

private theorem block_read (z a : ListExp n) (c : ℤ) :
    (block a c (horiz z)).coeff (vert z) = (Finsupp.single a c) z := by
  have hh : ((horiz z : Powers n) = horiz a ∧ vert z = vert a) ↔ z = a := by
    constructor
    · rintro ⟨hx, hy⟩
      funext i
      exact Prod.ext (congrFun hx i) (DFunLike.congr_fun hy i)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  rw [block, Finsupp.single_apply]
  split
  next hx =>
    rw [coeff_monomial]
    simp only [hx, true_and] at hh
    simp only [hh]
  next hx =>
    rw [ite_eq_right (fun h => hx (hh.mpr h).1)]
    rfl

theorem detTable_read (f : ListExp n) (σ : Permutation n) (z : ListExp n) :
    readEntry (detTable f) σ z = (if σ = 1 then alternatingSum f else 0) z := by
  by_cases hs : σ = 1
  · subst σ
    simp only [readEntry, detTable, ite_true, coeff_sum, alternatingSum, sum_apply]
    exact sum_congr rfl fun π _ => block_read z _ _
  · have hn : σ.toEmbedding ≠ (1 : Permutation n).toEmbedding :=
      fun he => hs (Equiv.toEmbedding_injective he)
    rw [readEntry, detTable, ite_eq_right hn, ite_eq_right hs]
    rfl

end Plane

end
end CommutingLifts
