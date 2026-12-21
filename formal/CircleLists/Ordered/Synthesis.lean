import CircleLists.Ordered.DifferenceEnergy

/-! Energy of the inverse on partially synthesized right sides and sharp norm for each adjoint block. -/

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

omit [CompleteSpace H] [∀ i, CompleteSpace (K i)] in
theorem mass_le {a : Finset I} (h : a ⊆ s) (x : H) : mass P a x ≤ mass P s x :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

theorem solve_from {a : Finset I} (h : a ⊆ s) (v : (i : I) → K i) (y : H)
    (he : system P s y = ∑ i ∈ a, adjoint (P i) (v i)) :
    cost P s y ≤ ∑ i ∈ a, ‖v i‖^2 ∧ 4*‖y‖^2 ≤ ∑ i ∈ a, ‖v i‖^2 := by
  have hf := system_form P s y
  rw [he,sum_inner,Complex.re_sum] at hf
  have hi (i : I) : (⟪adjoint (P i) (v i),y⟫_ℂ).re ≤ ‖v i‖ * ‖P i y‖ := by
    rw [adjoint_inner_left]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hh (r : ℝ) (hr : 0 ≤ r) :
      2*r*(‖y‖^2 + mass P s y) ≤ (∑ i ∈ a, ‖v i‖^2) + r^2 * mass P a y := by
    rw [←hf,mass,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
    refine sum_le_sum (fun i _ => ?_)
    have hh' := mul_le_mul_of_nonneg_left (hi i) hr
    nlinarith only [hh',sq_nonneg (‖v i‖-r*‖P i y‖)]
  unfold cost
  constructor
  · linarith only [hh 1 zero_le_one,mass_le P s h y,sq_nonneg ‖y‖]
  · linarith only [hh 2 (by norm_num),mass_le P s h y]

theorem block_adjoint {i : I} (hi : i ∈ s) (v : K i) :
    cost P s (solve P s (adjoint (P i) v)) ≤ ‖v‖^2 ∧
    4*‖solve P s (adjoint (P i) v)‖^2 ≤ ‖v‖^2 := by
  let a : (i : I) → K i := Function.update (fun j => (0 : K j)) i v
  have h : {i} ⊆ s := singleton_subset_iff.mpr hi
  have he := solve_from P s h a (solve P s (adjoint (P i) v))
  simp only [sum_singleton,a,Function.update_self,system_solve] at he
  exact he True.intro

theorem block_norm {i : I} (hi : i ∈ s) :
    ‖(solve P s).comp (adjoint (P i))‖ ≤ 1/2 := by
  apply opNorm_le_bound _ (by norm_num)
  intro v
  rw [comp_apply]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [(block_adjoint P s hi v).2]

end Hilbert

end CircleLists.Ordered
