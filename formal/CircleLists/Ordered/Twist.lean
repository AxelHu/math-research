import CircleLists.Ordered.Synthesis

/-! Conjugated bounded left multipliers and their uniform contribution to the inverse. -/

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

def twist := ∑ i ∈ s, (adjoint (P i)).comp ((M i).comp (P i))

theorem twist_apply (x : H) :
    twist P s M x = ∑ i ∈ s, adjoint (P i) (M i (P i x)) := by
  simp only [twist,ContinuousLinearMap.sum_apply,comp_apply]

variable {s} {C : ℝ}

theorem twist_bound {a : Finset I} (ha : a ⊆ s) (hb : ∀ i ∈ a, ‖M i‖ ≤ C) (x : H) :
    cost P s (solve P s (twist P a M x)) ≤ C^2 * mass P a x ∧
    4*‖solve P s (twist P a M x)‖^2 ≤ C^2 * mass P a x := by
  have hv := solve_from P s ha (fun i => M i (P i x)) (solve P s (twist P a M x))
    (by rw [system_solve,twist_apply])
  have ht : ∑ i ∈ a, ‖M i (P i x)‖^2 ≤ C^2 * mass P a x := by
    rw [mass,Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have h := (M i).le_of_opNorm_le (hb i hi) (P i x)
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  exact ⟨hv.1.trans ht,hv.2.trans ht⟩

def sandwich (s : Finset I) := solve P s * twist P s M * solve P s

theorem sandwich_bound (hc : 0 ≤ C) (hb : ∀ i ∈ s, ‖M i‖ ≤ C) :
    ‖sandwich P M s‖ ≤ C/4 := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  rw [sandwich,mul_apply,mul_apply]
  have hh := (twist_bound P M (Subset.refl s) hb (solve P s x)).2.trans
    (mul_le_mul_of_nonneg_left (solve_mass P s x) (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hh]

end Hilbert

end CircleLists.Ordered
