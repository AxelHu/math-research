import CircleLists.Ordered.Twist

/-! Differentiate the two-sided differences algebraically and group the terms handled by the enlarged system. -/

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
variable (M : (i : I) → K i →L[ℂ] K i)
variable (e : Finset I) [DecidableEq I]

def changeRate := -sandwich P M s - (-sandwich P M (s ∪ e))

def correctionRate :=
  solve P (s ∪ e) *
    (twist P e M * solve P (s ∪ e) - twist P s M * delta P s e)

variable {s e} (h : Disjoint s e)
include h

theorem twist_union :
    twist P (s ∪ e) M = twist P s M + twist P e M := sum_union h

theorem split_rate :
    changeRate P s M e =
      correctionRate P s M e - delta P s e * twist P s M * solve P s := by
  rw [changeRate,correctionRate,sandwich,sandwich,delta,twist_union P M h]
  noncomm_ring

theorem split_vector (x : H) :
    changeRate P s M e x =
      correctionRate P s M e x - delta P s e (twist P s M (solve P s x)) := by
  rw [split_rate P M h,sub_apply,mul_apply,mul_apply]

theorem old_new_budget (x : H) :
    mass P s (delta P s e x) + mass P e (solve P (s ∪ e) x) ≤ mass P e (solve P s x) := by
  have ho := old_cost P h x
  have hn := new_cost P h x
  have ht := cost_nn P (s ∪ e) (delta P s e x)
  unfold cost at ho
  linarith only [ho,hn,ht,sq_nonneg ‖delta P s e x‖]

end Hilbert

end CircleLists.Ordered
