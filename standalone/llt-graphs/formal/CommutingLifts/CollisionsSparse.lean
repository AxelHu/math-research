module
public import CommutingLifts.CollisionsCancelEdges
public import CommutingLifts.CumulantsCumulantShift

/-!
# The exact normalized cumulant of a sparse three-color example
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset Polynomial
open scoped Classical

namespace Four

variable {V C T : Type} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s m n : ℕ}


attribute [local instance] ChainWeight.partType

/-- Every proper partition keeps at most one attack. In particular all
the color restrictions of the two four-box pairs can be read off linearly. -/
structure Sparse (g : Grid (Fin n) C T) (c : T → Clr 2) : Prop where
  orderless : Free g
  size : n = 3 ∨ n = 4
  few_edges : ∀ π : Part 2, π ≠ ⊤ → (retained g c π).card ≤ 1

namespace Sparse
variable {g : Grid (Fin n) C T} {c : T → Clr 2} (h : Sparse g c)

include h

theorem proper (π : Part 2) (hp : π ≠ ⊤) (m : ℕ) :
    Regular.character (start g c) π m = affinePart n (retained g c π).card m := by
  rw [character_edges h.orderless]
  exact few h.size (h.few_edges π hp) (fun _ h' => distinct h') m

theorem normalized (m : ℕ) :
    (varQ m-1)^2 * (start g c).cumulant m =
      graph (darts g) m - affinePart n (darts g).card m := by
  have he : (varQ m-1)^2 = MvPolynomial.C (σ := Fin m) ((X-1)^2 : ℤ[X]) := by
    rw [map_pow,map_sub,map_one]
  rw [he,← Grid.Setting.normalization,Grid.Setting.rawLLT]
  simp only [← Regular.product]
  rw [← sub_zero (∑ π : Part 2, _),← vanish_affine g c n m,← sum_sub_distrib,
    sum_eq_single_of_mem ⊤ (mem_univ _)]
  · rw [character_edges h.orderless,top_retained]
    simp [Series.mu,ChainWeight.one_block]
  exact fun π _ hp => by rw [h.proper _ hp,sub_self]

theorem identify {y : Poly m}
    (he : graph (darts g) m - affinePart n (darts g).card m = (varQ m-1)^2 * y) :
    (start g c).cumulant m = y := by
  have hn : (varQ m-1)^2 ≠ 0 := by
    have hn := MvPolynomial.C_ne_zero (σ := Fin m) |>.mpr (Alternant.nonzero 2)
    rw [map_pow,map_sub,map_one] at hn
    exact hn
  exact mul_left_cancel₀ hn ((h.normalized m).trans he)

end Sparse
end Four

end Collisions

end
end CommutingLifts
