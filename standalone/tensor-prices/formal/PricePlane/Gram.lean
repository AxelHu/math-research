module

public import PricePlane.Raise

/-!
# Gram operator and positivity of diagonal generators
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Gate

open Matrix Fintype
variable {B J : Type*} [LinearOrder B] [Fintype B] [Fintype J] (e : J × J ≃ B)

theorem lift_apply (a b : J) (x : Space B) :
    act (lift e a b) x = ∑ i, act (create (e (i,a))) (act (remove (e (i,b))) x) := by
  simp only [← act_mul]
  simp only [lift,act,map_sum,LinearMap.sum_apply]

theorem diagonal_pos (a : J) (x : Space B) : 0 ≤ (inner ℂ x (act (lift e a a) x)).re := by
  rw [lift_apply,inner_sum,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [← remove_adj,act_adj,LinearMap.adjoint_inner_right]
  exact inner_self_nonneg (𝕜 := ℂ)

theorem inner_back (x y : J → Space B) :
    ∑ i, inner ℂ (middle e x i) (y i) = ∑ j, inner ℂ (x j) (back e y j) := by
  simp only [middle,back,sum_inner,inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← create_adj,act_adj,LinearMap.adjoint_inner_right]

variable [DecidableEq J]

theorem gram (v : J → Space B) (j : J) :
    back e (middle e v) j + (∑ k, act (lift e k j) (v k)) = card J • v j := by
  have split (i k : J) :
      act (remove (e (i,j))) (act (create (e (i,k))) (v k)) +
        act (create (e (i,k))) (act (remove (e (i,j))) (v k)) =
      if j = k then v k else 0 := by
    rw [← act_mul,← act_mul,← act_add,remove_create]
    simp only [e.apply_eq_iff_eq,Prod.mk.injEq,true_and]
    split
    · exact DFunLike.congr_fun (Matrix.toLpLin_one (R := ℂ) (n := Finset B) 2) _
    · simp [act]
  simp only [back,middle,map_sum,lift_apply]
  rw [Finset.sum_comm (f := fun k i => act (create (e (i,k))) (act (remove (e (i,j))) (v k))),
    ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib,split,Fintype.sum_ite_eq,Finset.sum_const,
    Finset.card_univ]

end PhasePrices.Plane.Gate
