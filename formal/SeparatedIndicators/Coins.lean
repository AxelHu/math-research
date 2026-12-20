import SeparatedIndicators.Window
import Mathlib.Data.Fintype.BigOperators

/-!
Finite coin extension. An edge is selected only when the preceding
edge is absent and a fresh coin succeeds. Earlier events are preserved.
-/

noncomputable section
namespace SeparatedIndicators.Window
open Finset

variable {α : Type} [Fintype α]

def chance (π : α → ℝ) (E : α → Prop) : ℝ := by
  classical
  exact ∑ a, if E a then π a else 0

def extend (π : α → ℝ) (p : ℝ) (z : α × Bool) :=
  if z.2 then π z.1*p else π z.1*(1-p)

def lastEvent (H : α → Prop) (z : α × Bool) := z.2 = true ∧ ¬H z.1

omit [Fintype α] in
theorem extend_nonneg {π : α → ℝ} (hπ : ∀ a, 0 ≤ π a)
    {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (z : α × Bool) :
    0 ≤ extend π p z := by
  unfold extend
  split
  · exact mul_nonneg (hπ _) hp
  · exact mul_nonneg (hπ _) (sub_nonneg.mpr hu)

theorem extend_sum {π : α → ℝ} (hπ : ∑ a, π a = 1) (p : ℝ) :
    ∑ z, extend π p z = 1 := by
  rw [Fintype.sum_prod_type,← hπ]
  apply sum_congr rfl
  intro a _
  simp [extend]
  ring

theorem chance_lift (π : α → ℝ) (p : ℝ) (E : α → Prop) :
    chance (extend π p) (fun z => E z.1) = chance π E := by
  classical
  rw [chance,chance,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  by_cases he : E a <;> simp [extend,he]
  ring

theorem chance_last {π : α → ℝ} (hπ : ∑ a, π a = 1) (p : ℝ) (H : α → Prop) :
    chance (extend π p) (lastEvent H) = (1-chance π H)*p := by
  classical
  rw [chance,chance,Fintype.sum_prod_type,← hπ,← sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro a _
  by_cases hh : H a <;> simp [extend,lastEvent,hh]

theorem chance_joint {π : α → ℝ} (hπ : ∀ a, 0 ≤ π a)
    {p : ℝ} (hp : 0 ≤ p) (E H : α → Prop) :
    chance (extend π p) (fun z => E z.1 ∧ lastEvent H z) ≤ chance π E*p := by
  classical
  rw [chance,chance,Fintype.sum_prod_type,sum_mul]
  apply sum_le_sum
  intro a _
  have hu := mul_nonneg (hπ a) hp
  by_cases he : E a <;> by_cases hh : H a <;>
    simp [extend,lastEvent,he,hh,hu]

theorem chance_empty (π : α → ℝ) : chance π (fun _ => False) = 0 := by
  simp [chance]

end SeparatedIndicators.Window
