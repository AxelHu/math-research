import MultiplicativeConvolutions.CoordinateProjectionParameters

/-! The complement readout of every orthogonal projection lies in a single compact matrix family and physical coefficient budget. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactReadoutBudget
open Set Module
open MultiplicativeConvolutions.CompactProjectionParameters
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.ClockMatrixObservations
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
def allProj (I : Type*) [Fintype I]:=family (E:=EuclideanSpace ℝ I) (Fintype.card I) (Fintype.card I)
theorem all_compact : IsCompact (allProj I):=compact_family _ _
theorem star_mem (U : Submodule ℝ (EuclideanSpace ℝ I)) : U.starProjection∈allProj I:=by
  have hr (T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) : rankN T≤Fintype.card I:=(LinearMap.range T.toLinearMap).finrank_le.trans_eq finrank_euclideanSpace
  exact ⟨isStarProjection_iff_eq_starProjection.mpr ⟨U,inferInstance,rfl⟩,hr _,hr _⟩
theorem compact_budget (C : ∀ i,CodingData (E i) (m i)) (W : Set (J→I→ℝ)) (hW : IsCompact W) :
    ∃ B : ℕ,∀ A∈W,∀ j,diameterBudget A C j≤B:=by
  have hcont (j : J) : Continuous (fun A=>diameterBudget A C j):=by unfold diameterBudget;fun_prop
  choose z hz using fun j=>hW.bddAbove_image (hcont j).continuousOn
  refine ⟨∑ j,⌈z j⌉₊,fun A hA j=>(hz j ⟨A,hA,rfl⟩).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.single_le_sum (fun k _=>Nat.zero_le ⌈z k⌉₊) (Finset.mem_univ j))))⟩
end MultiplicativeConvolutions.CompactReadoutBudget
