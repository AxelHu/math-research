import MultiplicativeConvolutions.FiniteStrictDescent
import MultiplicativeConvolutions.ErasureRank

/-! Along an actual unit-drop chain kernels nest and rank falls by
exactly the number of erasures. The first map restricted to the
terminal kernel has exactly that rank. -/
noncomputable section
namespace MultiplicativeConvolutions.ErasureChainDimensions
open Module
open MultiplicativeConvolutions.FiniteStrictDescent
open MultiplicativeConvolutions.ErasureRank
open MultiplicativeConvolutions.OriginalRateKernelInvariant

variable {I J : Type*} [Fintype I] [Fintype J] (D : (J→I→ℝ)→ℝ)
    (hKer : ∀ P Q,LinearMap.ker (matrixLinear P)=LinearMap.ker (matrixLinear Q)→D P=D Q)

include hKer in
theorem chain_dimensions {l : ℕ} {P Q : J→I→ℝ}
    (h : Chain erase (fun z=>∃ j,0 < |z j|) D l P Q) :
    LinearMap.ker (matrixLinear P)≤LinearMap.ker (matrixLinear Q) ∧
    finrank ℝ (LinearMap.range (matrixLinear Q))+l=finrank ℝ (LinearMap.range (matrixLinear P)) := by
  induction h with
  | nil x => exact ⟨le_rfl,by simp⟩
  | @cons n A Y z hz hD _ ih =>
    have hk : LinearMap.ker (matrixLinear A)≠LinearMap.ker (matrixLinear (erase A z)) := by
      intro he
      have h' := hKer _ _ he
      linarith only [h',hD]
    have hr := erase_rank_exact A z hz hk
    exact ⟨(kernel_le_erase A z).trans ih.1,by omega⟩

include hKer in
theorem chain_kernel_dimensions {l : ℕ} {P Q : J→I→ℝ}
    (h : Chain erase (fun z=>∃ j,0 < |z j|) D l P Q) :
    finrank ℝ (LinearMap.ker (matrixLinear Q))=finrank ℝ (LinearMap.ker (matrixLinear P))+l ∧
    finrank ℝ (LinearMap.range ((matrixLinear P).domRestrict (LinearMap.ker (matrixLinear Q))))=l := by
  obtain ⟨hK,hR⟩ := chain_dimensions D hKer h
  have hP := (matrixLinear P).finrank_range_add_finrank_ker
  have hQ := (matrixLinear Q).finrank_range_add_finrank_ker
  have hd : finrank ℝ (LinearMap.ker (matrixLinear Q))=finrank ℝ (LinearMap.ker (matrixLinear P))+l := by omega
  refine ⟨hd,?_⟩
  have h₀ := ((matrixLinear P).domRestrict (LinearMap.ker (matrixLinear Q))).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict,(Submodule.comapSubtypeEquivOfLe hK).finrank_eq] at h₀
  omega

end MultiplicativeConvolutions.ErasureChainDimensions
