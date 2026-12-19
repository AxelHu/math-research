import MultiplicativeConvolutions.ClockMatrixObservations
import Mathlib.Topology.Compactness.Compact

/-! A compact family of matrix readouts has a finite net for the
row-weighted clock diameter norm at every fixed block resolution. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockObservationFiniteNet

open Set Topology
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  (C : ∀ i,CodingData (E i) (m i))

omit [Fintype J] in
theorem continuous_diameterBudget_diff (P₀ : J→I→ℝ) (j : J) :
    Continuous (fun P : J→I→ℝ=>diameterBudget (fun a i=>P a i-P₀ a i) C j) := by
  unfold diameterBudget
  apply continuous_finset_sum
  intro i _
  have h0 : Continuous (fun P : J→I→ℝ=>P j) := continuous_apply j
  have h1 : Continuous (fun P : J→I→ℝ=>P j i) := (continuous_apply i).comp h0
  exact (continuous_abs.comp (h1.sub continuous_const)).mul continuous_const

theorem compact_readout_net (K : Set (J→I→ℝ)) (hK : IsCompact K) (r : ℝ) :
    ∃ F : Finset K,∀ P∈K,∃ Q∈F,∀ j,Real.exp r*diameterBudget (fun a i=>P a i-Q.val a i) C j≤1 := by
  let U (Q : K) := ⋂ j,{P : J→I→ℝ | Real.exp r*diameterBudget (fun a i=>P a i-Q.val a i) C j<1}
  have hOpen (Q : K) : IsOpen (U Q) := isOpen_iInter_of_finite fun j=>
    isOpen_lt (continuous_const.mul (continuous_diameterBudget_diff C Q.val j)) continuous_const
  have hCover : K⊆⋃ Q : K,U Q := by
    intro P hP
    refine mem_iUnion.mpr ⟨⟨P,hP⟩,?_⟩
    simp [U,diameterBudget]
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover U hOpen hCover
  refine ⟨F,fun P hP=>?_⟩
  obtain ⟨Q,hQ,hU⟩ := mem_iUnion₂.mp (hF hP)
  exact ⟨Q,hQ,fun j=>(mem_iInter.mp hU j).le⟩

end MultiplicativeConvolutions.ClockObservationFiniteNet
