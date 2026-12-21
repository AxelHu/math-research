import CircleLists.Ordered.IndependentPins

/-! Exact expected finite pair sum, including all repeated sample indices. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
variable {K : Z × Z → ℝ} (hk : Integrable K (ρ.prod ρ))
variable (hd : Integrable (fun z => K (z,z)) ρ)
include hk hd

theorem pair_mean {I : Type*} [Fintype I] [DecidableEq I] (i j : I) :
    Integrable (fun v : I → Z => K (v i,v j)) (samples ρ I) ∧
    (∫ v : I → Z, K (v i,v j) ∂samples ρ I) =
      (∫ p, K p ∂(ρ.prod ρ)) +
        if i = j then (∫ z, K (z,z) ∂ρ) - (∫ p, K p ∂(ρ.prod ρ)) else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,add_sub_cancel]
    exact ⟨(eval_pin ρ i).integrable_comp_of_integrable hd,
      integral_preserved _ (eval_pin ρ i) hd⟩
  · rw [if_neg h,add_zero]
    exact ⟨(eval_pair ρ h).integrable_comp_of_integrable hk,
      integral_preserved _ (eval_pair ρ h) hk⟩

theorem total_mean (n : ℕ) :
    (∫ v : Fin (n+1) → Z, ∑ i, ∑ j, K (v i,v j) ∂samples ρ (Fin (n+1))) =
      (n+1:ℝ) * ((∫ z, K (z,z) ∂ρ) + (n:ℝ) * (∫ p, K p ∂(ρ.prod ρ))) := by
  rw [integral_finset_sum univ (fun i _ =>
    integrable_finset_sum univ (fun j _ => (pair_mean hk hd i j).1))]
  simp_rw [integral_finset_sum univ (fun j _ => (pair_mean hk hd _ j).1)]
  simp_rw [fun i j => (pair_mean hk hd i j).2,Finset.sum_add_distrib]
  simp [Finset.sum_const]
  ring

end Average

end CircleLists.Ordered
