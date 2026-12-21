import CircleLists.Ordered.TwoSided

/-! The cutoff difference and its derivative have controlled square energy on every finite orthonormal family. -/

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
variable {s} {e : Finset I} [DecidableEq I]

def traceCost (s : Finset I) (Y : H →L[ℂ] H) (B : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → H), Orthonormal ℂ v →
    ∑ j, cost P s (Y (v j)) ≤ B

variable {P} {C B : ℝ} (h : Disjoint s e) (hb : budget P e B)
include h hb

theorem delta_trace : traceCost P (s ∪ e) (delta P s e) B := by
  intro n v hv
  have hm := hb.mass_bound (solve_norm P s) hv
  rw [one_pow,one_mul] at hm
  exact le_trans (sum_le_sum (fun j _ => delta_bound P h (v j))) hm

theorem rate_trace (hc : 0 ≤ C) (hm : ∀ i ∈ s ∪ e, ‖M i‖ ≤ C) :
    traceCost P (s ∪ e) (changeRate P s M e) ((5*C/4)^2 * B) := by
  intro n v hv
  have h₁ := hb.mass_bound (solve_norm P s) hv
  have hs : ∀ i ∈ s, ‖M i‖ ≤ C := fun i hi => hm i (mem_union_left _ hi)
  have h₂ := hb.mass_bound (sandwich_bound P M hc hs) hv
  apply le_trans (sum_le_sum (s:=univ) (fun j _ => rate_energy P M h hm (v j)))
  rw [sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
  have hu := mul_le_mul_of_nonneg_left h₁ (sq_nonneg C)
  linarith only [hu,h₂]

end Hilbert

end CircleLists.Ordered
