import PeakFlat.DyadicPackingMeasure

/-! The countable cover characterization bounds Hausdorff dimension
from above, for sets and for both dimensions of the measure. -/
noncomputable section
namespace PeakFlat.PackingMeasureComparison
open MeasureTheory Measure Filter Topology Set Metric Finset Module
open PeakFlat.DyadicMeshCoverRate PeakFlat.EventualFiniteCovers PeakFlat.EuclideanGrid
  PeakFlat.DyadicPackingMeasure PeakFlat.HausdorffRate
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem dimH_of_dyadic_box_bound (S : Set V) {s : ℝ} (hs : 0≤s)
    (h : HasDyadicBoxRate S s) : dimH S≤ENNReal.ofReal s := by
  obtain ⟨C,hC,H⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  have hE (n : ℕ) := hN (n+N) (Nat.le_add_left N n)
  choose A hS hA using hE
  have H' : S⊆fullCover A (fun n=>mesh (dyadic (n+N))) := by
    intro x hx
    apply Set.mem_iUnion.mpr
    refine ⟨0,Set.mem_iInter.mpr (fun n=>Set.mem_iInter.mpr (fun _=>hS n hx))⟩
  exact (dimH_mono H').trans (full_dyadic_cover_dimH A N hC hs hA)

theorem dimH_pack_set_le (S : Set V) : (dimH S).toReal≤packingDim S := by
  have hN : {s : ℝ | HasPackingRate S s}.Nonempty := ⟨_,ambient_has_packing_rate S⟩
  refine le_csInf hN (fun s h=>?_ )
  obtain ⟨hs,T,hT,hRate⟩ := h
  have H := dimH_mono hT
  rw [dimH_iUnion] at H
  have H' := H.trans (iSup_le (fun i=>dimH_of_dyadic_box_bound (T i) hs (hRate i)))
  have H'' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H'
  rwa [ENNReal.toReal_ofReal hs] at H''

theorem hausdorff_pack_measure_bounds (ν : Measure V) [IsProbabilityMeasure ν] :
    hausdorffLowerDim ν≤packingLowerDim ν ∧ hausdorffUpperDim ν≤packingUpperDim ν ∧
    packingLowerDim ν≤packingUpperDim ν ∧ packingUpperDim ν≤finrank ℝ V := by
  let L := packingDim '' {S : Set V | 0<ν S}
  let U := packingDim '' {S : Set V | ν S=1}
  let LH := (fun S : Set V=>(dimH S).toReal) '' {S : Set V | 0<ν S}
  let UH := (fun S : Set V=>(dimH S).toReal) '' {S : Set V | ν S=1}
  have hL : packingDim (Set.univ : Set V)∈L := ⟨_,by simp only [mem_setOf_eq,measure_univ,zero_lt_one],rfl⟩
  have hU : packingDim (Set.univ : Set V)∈U := ⟨_,measure_univ,rfl⟩
  have hLU : U⊆L := by
    rintro _ ⟨S,hS,rfl⟩
    exact ⟨S,show 0<ν S from hS ▸ zero_lt_one,rfl⟩
  have hLH : BddBelow LH := ⟨0,by rintro _ ⟨S,_,rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hUH : BddBelow UH := ⟨0,by rintro _ ⟨S,_,rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hL₀ : BddBelow L := ⟨0,by rintro _ ⟨S,_,rfl⟩; exact (packed_dim_bounds S).1⟩
  have hU₀ : BddBelow U := hL₀.mono hLU
  refine ⟨le_csInf ⟨_,hL⟩ ?_, le_csInf ⟨_,hU⟩ ?_,csInf_le_csInf hL₀ ⟨_,hU⟩ hLU,
    (csInf_le hU₀ hU).trans (packed_dim_bounds _).2⟩
  · rintro _ ⟨S,hS,rfl⟩
    exact (csInf_le hLH ⟨S,hS,rfl⟩).trans (dimH_pack_set_le S)
  · rintro _ ⟨S,hS,rfl⟩
    exact (csInf_le hUH ⟨S,hS,rfl⟩).trans (dimH_pack_set_le S)

theorem packingUpperDim_le_rate (ν : Measure V) [IsProbabilityMeasure ν]
    (S : Set V) (hS : ν S=1) {s : ℝ} (hs : HasPackingRate S s) :
    packingUpperDim ν≤s := by
  have hP : BddBelow (packingDim '' {S : Set V | ν S=1}) :=
    ⟨0,by rintro _ ⟨S,_,rfl⟩; exact (packed_dim_bounds S).1⟩
  have hQ : BddBelow {s : ℝ | HasPackingRate S s} := ⟨0,fun _ h=>h.1⟩
  exact (csInf_le hP ⟨S,hS,rfl⟩).trans (csInf_le hQ hs)

#print axioms hausdorff_pack_measure_bounds
#print axioms packingUpperDim_le_rate
end PeakFlat.PackingMeasureComparison
