import MultiplicativeConvolutions.IdentityFullPrefixEntropy

/-! Identity readout budgets are precisely the physical arm diameter
bounds (including any sign of the state), so a single original compact
budget also works for all the grouped and canonical models. -/
noncomputable section
namespace MultiplicativeConvolutions.IdentityMatrixBudget
open MultiplicativeConvolutions.IdentityFullPrefixEntropy
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.EuclideanKernelProjection
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open scoped Classical
variable {I : Type*} [Fintype I]

theorem id_entry (j i : I) : idMatrix I j i=if i=j then 1 else 0 := by
  change coords (coords.symm (Pi.single i (1:ℝ))) j=_
  rw [LinearEquiv.apply_symm_apply]
  by_cases h : i=j
  · subst j;rw [if_pos rfl,Pi.single_eq_same]
  · rw [if_neg h,Pi.single_eq_of_ne (Ne.symm h)]

theorem id_budget {E : I→Set ℝ} {m : I→ℕ} (C : ∀ i,CodingData (E i) (m i)) (i : I) :
    diameterBudget (idMatrix I) C i=(C i).D := by
  unfold diameterBudget
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [id_entry]
  · intro j _ hj;simp [id_entry,hj]
end MultiplicativeConvolutions.IdentityMatrixBudget
