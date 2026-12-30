module

public import PricePlane.Spectrum

/-!
# Attainment of the common-gate bound

Fill every position of a single row. The test vector in component j
is that row with position j removed, including the exterior sign.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Gate

open Fintype Matrix
variable {B : Type*} [LinearOrder B] [Fintype B]

def basisVector (s : Finset B) : Space B :=
  WithLp.toLp 2 fun t => if s = t then 1 else 0

omit [Fintype B] in
theorem basis_ne (s : Finset B) : basisVector s ≠ (0 : Space B) := by
  intro h
  have he := congrArg (fun v : Space B => v s) h
  simp [basisVector] at he

theorem make_dead {s : Finset B} {i : B} (hi : i ∈ s) :
    act (create i) (basisVector s) = 0 := by
  ext t
  change (∑ u, create i t u * basisVector s u) = 0
  apply Finset.sum_eq_zero
  intro u _
  by_cases h : s = u
  · subst u
    simp [create,hi]
  · simp [basisVector,h]

theorem kill_dead {s : Finset B} {i : B} (hi : i ∉ s) :
    act (remove i) (basisVector s) = 0 := by
  ext t
  change (∑ u, remove i t u * basisVector s u) = 0
  apply Finset.sum_eq_zero
  intro u _
  by_cases h : s = u
  · subst u
    simp [remove,hi]
  · simp [basisVector,h]

theorem restore (x : Space B) (i : B) (hi : act (create i) x = 0) :
    act (create i) (act (remove i) x) = x := by
  have h := remove_create i i
  rw [ite_eq_left rfl] at h
  have h₁ := congrArg (fun M => act M x) h
  rw [act_add,act_mul,act_mul,hi,map_zero,zero_add] at h₁
  exact h₁.trans (DFunLike.congr_fun (Matrix.toLpLin_one (R := ℂ) (n := Finset B) 2) x)

variable {d : ℕ} (e : Fin d × Fin d ≃ B) (r : Fin d)

def full := basisVector (Finset.univ.image (fun k => e (r,k)))
def holes (j : Fin d) := act (remove (e (r,j))) (full e r)

theorem full_dead (j : Fin d) : act (create (e (r,j))) (full e r) = 0 :=
  make_dead (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem holes_ne (j : Fin d) : holes e r j ≠ 0 := by
  intro h
  have he := restore _ _ (full_dead e r j)
  rw [show act (remove (e (r,j))) (full e r) = 0 from h,map_zero] at he
  exact basis_ne _ he.symm

theorem full_lift (k j : Fin d) :
    act (lift e k j) (full e r) = if k = j then full e r else 0 := by
  rw [lift_apply,Fintype.sum_eq_single r]
  · by_cases h : k = j
    · subst k
      rw [ite_eq_left rfl,restore _ _ (full_dead e r j)]
    have hc := remove_create (e (r,j)) (e (r,k))
    rw [ite_eq_right (by simp [Ne.symm h])] at hc
    have he := congrArg (fun M => act M (full e r)) hc
    rw [act_add,act_mul,act_mul,full_dead,map_zero,zero_add] at he
    rw [ite_eq_right h,he]
    simp [act]
  · intro i hi
    have h : e (i,j) ∉ Finset.univ.image (fun k => e (r,k)) := by
      simp [Ne.symm hi]
    rw [full,kill_dead h,map_zero]

theorem lift_holes (k j : Fin d) :
    act (lift e k j) (holes e r k) = (if k = j then holes e r k else 0) - holes e r j := by
  have h := congrArg (fun M => act M (full e r)) (remove_lift e k j r k)
  rw [ite_eq_left rfl,act_add,act_mul,act_mul,full_lift] at h
  unfold holes
  rw [eq_sub_of_add_eq h.symm]
  split <;> simp

end PhasePrices.Plane.Gate
