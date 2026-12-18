import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! The rank comparison used in a constant-rank chart: when the chosen
output coordinates have full row rank, they detect every nonzero
tangent vector in the actual image of the differential. -/
noncomputable section
namespace ProductFibres.LocalRankKernel
open Function Module

variable {P V Q : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

theorem ker_comp_eq_ker_of_surjective_rank
    (D : P→L[ℝ] V) (L : V→L[ℝ] Q) [FiniteDimensional ℝ D.range]
    (hSurj : Function.Surjective (L.comp D))
    (hRank : finrank ℝ D.range≤finrank ℝ Q) :
    (L.comp D).ker=D.ker := by
  let R : D.range→ₗ[ℝ] Q := L.toLinearMap.comp D.range.subtype
  have hR : Surjective R := fun y => by
    obtain ⟨x,hx⟩ := hSurj y
    exact ⟨⟨D x,⟨x,rfl⟩⟩,hx⟩
  have hRev := R.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hR,finrank_top] at hRev
  have hEq : finrank ℝ D.range=finrank ℝ Q := le_antisymm hRank hRev
  have hRi : Injective R := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEq).mpr hR
  ext x
  change L (D x)=0↔D x=0
  refine ⟨fun hx=>?_,fun hx=>by rw [hx,map_zero]⟩
  have H : (⟨D x,⟨x,rfl⟩⟩:D.range)=0 := hRi (by change L (D x)=L 0; simpa only [map_zero] using hx)
  exact congrArg (fun u : D.range=>(u:V)) H

#print axioms ker_comp_eq_ker_of_surjective_rank
end ProductFibres.LocalRankKernel
