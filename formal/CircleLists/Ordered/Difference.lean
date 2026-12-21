import CircleLists.Ordered.Solve

/-! Two exact energy identities for adjoining a disjoint group, without simultaneous diagonalization. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Hilbert

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : I → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
variable [∀ i, CompleteSpace (K i)]
variable (P : (i : I) → H →L[ℂ] K i) (s : Finset I)
variable (e : Finset I) [DecidableEq I]

def delta := solve P s - solve P (s ∪ e)

variable {s e} (h : Disjoint s e)
include h

theorem union_eq : system P (s ∪ e) = system P s + block P e := by
  rw [system,system,block,sum_union h,add_assoc]
  rfl

theorem delta_right : delta P s e * system P (s ∪ e) = solve P s * block P e := by
  rw [delta,sub_mul,left,union_eq P h,mul_add,left]
  abel

theorem delta_left : delta P s e * system P s = solve P (s ∪ e) * block P e := by
  have hu := left P (s ∪ e)
  rw [union_eq P h,mul_add] at hu
  rw [delta,sub_mul,left]
  exact sub_eq_of_eq_add' hu.symm

theorem change_forward :
    solve P s * block P e * solve P (s ∪ e) = delta P s e := by
  rw [←delta_right P h,mul_assoc,right,mul_one]

theorem change_reverse :
    solve P (s ∪ e) * block P e * solve P s = delta P s e := by
  rw [←delta_left P h,mul_assoc,right,mul_one]

theorem new_energy :
    delta P s e * system P (s ∪ e) * delta P s e =
      solve P s * block P e * solve P s - delta P s e := by
  rw [delta_right P h]
  calc
    _ = solve P s * block P e * solve P s - solve P s * block P e * solve P (s ∪ e) :=
      mul_sub _ _ _
    _ = _ := by rw [change_forward P h]

theorem old_energy :
    delta P s e * system P s * delta P s e =
      delta P s e - solve P (s ∪ e) * block P e * solve P (s ∪ e) := by
  rw [delta_left P h]
  calc
    _ = solve P (s ∪ e) * block P e * solve P s -
        solve P (s ∪ e) * block P e * solve P (s ∪ e) := mul_sub _ _ _
    _ = _ := by rw [change_reverse P h]

end Hilbert

end CircleLists.Ordered
