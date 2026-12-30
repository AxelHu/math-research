module
public import CommutingLifts.CollisionsLabelBlocks
public import CommutingLifts.CollisionsForestCumulant

/-!
# The spanning-tree identity from cancellation before division
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Cumulants.Cube Cumulants.Cube.Vertex
open Equiv Matrix Module Finset
open scoped Classical
universe u

attribute [local instance high] Split.regionEq
namespace Forest
open Regular Labelled Motion.Arrow Staircase

variable {I U : Type u} [LinearOrder I] {n s t m : ℕ} {K : Type*} [Field K]
    {A : Vertex n → Labelled I} {c : I → Clr s} {E : Edges s n}


omit [LinearOrder I] in
theorem cancel_direction {G : Type*} [AddCommGroup G] (f : Vertex n → G) (i : Fin n)
    (h : ∀ {x y}, Edge i x y → f x = f y) : difference f = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [difference]
    cases i using Fin.cases with
    | zero =>
      have he (x : Vertex n) : f (bit false x) - f (bit true x) = 0 :=
        sub_eq_zero.mpr (h (.head x))
      simp_rw [he]
      exact difference_zero
    | succ i =>
      apply ih _ i
      intro x y e
      rw [h (.later false e),h (.later true e)]

namespace Board

attribute [local instance] ChainWeight.partType
open Polynomial

variable [CharZero K] [Fintype U] {M : Board A K} (Z : M.Labels U)

include Z in
theorem unchanged (hl : M.Local c E) {i : Fin n} {x y : Vertex n} (e : Edge i x y)
    (π : Part s) (he : ¬π (E i).1 (E i).2) (m : ℕ) :
    character ((A x).setting c) π m = character ((A y).setting c) π m := by
  obtain ⟨R,hR,ht,hs⟩ := hl e π he
  exact ((M.forward e).all c π).equal (Z.e x) (Z.e y) (Z.act e) ht hs hR m

include Z in
theorem omit_partition (hl : M.Local c E) (π : Part s) (hπ : ¬ Inside E π) (m : ℕ) :
    difference (fun u => Series.mu π • character ((A u).setting c) π m) = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hπ
  apply cancel_direction _ i
  intro x y e
  rw [unchanged Z hl e π hi m]

include Z in
/-- In a spanning tree every proper partition separates an edge.
All such block products therefore cancel before any division. -/
theorem numerator {E : Edges n n} {c : I → Clr n}
    (hi : Independent E) (hl : M.Local c E) (m : ℕ) :
    difference (fun u => ((A u).setting c).rawLLT m) =
      difference (fun u => (A u).base.llt (fun _ => True) m) := by
  simp only [Grid.Setting.rawLLT,← Regular.product]
  rw [difference_sum,Finset.sum_eq_single_of_mem ⊤ (Finset.mem_univ _)]
  · simp only [Series.mu,ChainWeight.one_block,Nat.sub_self,Nat.factorial_zero,
      Nat.cast_one,pow_zero,one_mul,one_smul,Motion.whole_llt]
    rfl
  · exact fun π _ hp => omit_partition Z hl π (fun h => hp (spanning hi h)) m

include Z in
theorem tree_identity {E : Edges n n} {c : I → Clr n}
    (hi : Independent E) (hl : M.Local c E) (m : ℕ) :
    difference (fun u => (A u).base.llt (fun _ => True) m) =
      MvPolynomial.C ((X-1)^n : ℤ[X]) *
        difference (fun u => ((A u).setting c).cumulant m) := by
  rw [← numerator Z hi hl]
  simp only [Grid.Setting.normalization]
  exact difference_map (AddMonoidHom.mulLeft (MvPolynomial.C (σ := Fin m) ((X-1)^n : ℤ[X])))
    (fun u => ((A u).setting c).cumulant m)

end Board
end Forest

end Collisions

end
end CommutingLifts
