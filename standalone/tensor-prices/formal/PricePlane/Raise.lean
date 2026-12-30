module

public import PricePlane.Control

/-!
# Raising operators for the common middle gate

The action of a matrix unit on the column alphabet is lifted to the
whole exterior space. The two displayed commutation identities follow
directly from the signed incidence matrices.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Gate

open Matrix

variable {B J : Type*} [LinearOrder B] [Fintype B] [Fintype J] [DecidableEq J]

private theorem create_swap (x y z : B) :
    create x * remove y * create z = create z * (create x * remove y) +
      if y = z then create x else 0 := by
  have h := eq_sub_of_add_eq (remove_create y z)
  rw [Matrix.mul_assoc,h,mul_sub,← Matrix.mul_assoc (create x) (create z),
    eq_neg_of_add_eq_zero_left (create_create x z)]
  split <;> simp [Matrix.mul_assoc,add_comm]

variable (e : J × J ≃ B)

def lift (a b : J) : Fock B := ∑ i, create (e (i,a)) * remove (e (i,b))

omit [DecidableEq J] in
theorem lift_adj (a b : J) : (lift e a b)ᴴ = lift e b a := by
  simp [lift,conjTranspose_sum]

theorem lift_create (a b i j : J) :
    lift e a b * create (e (i,j)) = create (e (i,j)) * lift e a b +
      if b = j then create (e (i,a)) else 0 := by
  unfold lift
  rw [Finset.sum_mul,Finset.mul_sum]
  simp only [create_swap,Finset.sum_add_distrib,e.apply_eq_iff_eq,Prod.mk.injEq]
  by_cases h : b = j <;> simp [h]

theorem remove_lift (a b i j : J) :
    remove (e (i,j)) * lift e a b = lift e a b * remove (e (i,j)) +
      if a = j then remove (e (i,b)) else 0 := by
  have h := congrArg Matrix.conjTranspose (lift_create e b a i j)
  split <;> rename_i hab <;> simpa [lift_adj,hab] using h

def shift (a b : J) (v : J → Space B) (j : J) : Space B :=
  act (lift e a b) (v j) + if j = a then v b else 0

def back (v : J → Space B) (j : J) : Space B := ∑ i, act (remove (e (i,j))) (v i)

theorem forward (a b : J) (v : J → Space B) (i : J) :
    middle e (shift e a b v) i = act (lift e a b) (middle e v i) := by
  have aux (j : J) : act (lift e a b) (act (create (e (i,j))) (v j)) =
      act (create (e (i,j))) (act (lift e a b) (v j)) +
      if b = j then act (create (e (i,a))) (v j) else 0 := by
    rw [← act_mul,lift_create,act_add,act_mul]
    split <;> simp [act]
  have delta (j : J) : act (create (e (i,j))) (if j = a then v b else 0) =
      if j = a then act (create (e (i,j))) (v b) else 0 := by split <;> simp
  simp only [middle,shift,map_sum,map_add,delta,aux,
    Finset.sum_add_distrib,Fintype.sum_ite_eq,Fintype.sum_ite_eq']

theorem backward (a b : J) (v : J → Space B) :
    back e (fun i => act (lift e a b) (v i)) = shift e a b (back e v) := by
  funext j
  have aux (i : J) :
      act (remove (e (i,j))) (act (lift e a b) (v i)) =
        act (lift e a b) (act (remove (e (i,j))) (v i)) +
          if a = j then act (remove (e (i,b))) (v i) else 0 := by
    rw [← act_mul,remove_lift,act_add,act_mul]
    split <;> simp [act]
  by_cases h : a = j
  · subst j
    simp [shift,back,aux,Finset.sum_add_distrib]
  · simp [shift,back,aux,h,Ne.symm h]

theorem commute (a b : J) (v : J → Space B) :
    back e (middle e (shift e a b v)) = shift e a b (back e (middle e v)) := by
  rw [← backward,show middle e (shift e a b v) =
    (fun i => act (lift e a b) (middle e v i)) from funext (forward e a b v)]

end PhasePrices.Plane.Gate
