import MultiplicativeConvolutions.StationaryCouplingTrajectory
import Mathlib.MeasureTheory.Measure.Real

/-! Failure probabilities for adjacent pairs add under the original
stationary trajectory; a probability-one marginal support can be
imposed simultaneously on all of its coordinates. -/
noncomputable section
namespace MultiplicativeConvolutions.StationaryGoodPath
open MeasureTheory Filter Set
open MultiplicativeConvolutions.StationaryCouplingTrajectory
open scoped Classical BigOperators ENNReal

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]

set_option maxHeartbeats 1200000 in
theorem stationary_good_path (μ : Measure Z) [IsProbabilityMeasure μ]
    (π : Measure (Z×Z)) [IsProbabilityMeasure π] (hF : π.map Prod.fst=μ) (hS : π.map Prod.snd=μ)
    (B : Set (Z×Z)) (hB : MeasurableSet B) (ε : ℝ) (hε : π.real B≤ε)
    (S : Set Z) (hM : MeasurableSet S) (hSupp : μ Sᶜ=0) (N : ℕ) :
    ∃ ν : Measure (ℕ→Z), IsProbabilityMeasure ν ∧ (∀ i,ν.map (fun x=>x i)=μ) ∧
      ∃ U : Set (ℕ→Z),MeasurableSet U ∧ 1-(N:ℝ)*ε≤ν.real U ∧
        ∀ x∈U,(∀ i<N,(x i,x (i+1))∉B) ∧ (∀ i,x i∈S) := by
  obtain ⟨ν,hν,hMarg,hAdj⟩ := stationary_coupling_path μ π hF hS
  letI := hν
  let V (i : Fin N) : Set (ℕ→Z) := (fun x=>(x i.val,x (i.val+1))) ⁻¹' B
  let W (i : ℕ) : Set (ℕ→Z) := (fun x=>x i) ⁻¹' Sᶜ
  let U := ((⋃ i,V i)∪(⋃ i,W i))ᶜ
  have hV (i : Fin N) : MeasurableSet (V i) :=
    ((measurable_pi_apply i.val).prodMk (measurable_pi_apply (i.val+1))) hB
  have hW (i : ℕ) : MeasurableSet (W i) := measurable_pi_apply i hM.compl
  have hU : MeasurableSet U := ((MeasurableSet.iUnion hV).union (MeasurableSet.iUnion hW)).compl
  have hVmass (i : Fin N) : ν.real (V i)≤ε := by
    change (ν ((fun x=>(x i.val,x (i.val+1))) ⁻¹' B)).toReal≤ε
    rw [←Measure.map_apply ((measurable_pi_apply i.val).prodMk (measurable_pi_apply (i.val+1))) hB,
      hAdj i.val]
    exact hε
  have hWmass (i : ℕ) : ν (W i)=0 := by
    change ν ((fun x=>x i) ⁻¹' Sᶜ)=0
    rw [←Measure.map_apply (measurable_pi_apply i) hM.compl,hMarg i,hSupp]
  have hV' : ν.real (⋃ i,V i)≤(N:ℝ)*ε := by
    apply (measureReal_iUnion_fintype_le V).trans
    exact (Finset.sum_le_sum (fun i _=>hVmass i)).trans_eq (by simp [nsmul_eq_mul])
  have hW' : ν.real (⋃ i,W i)=0 := by
    rw [Measure.real,measure_iUnion_null_iff.mpr hWmass,ENNReal.toReal_zero]
  refine ⟨ν,hν,hMarg,U,hU,?_,?_⟩
  · unfold U
    rw [measureReal_compl ((MeasurableSet.iUnion hV).union (MeasurableSet.iUnion hW)),probReal_univ]
    have hUV := measureReal_union_le (μ:=ν) (⋃ i,V i) (⋃ i,W i)
    linarith only [hUV,hV',hW']
  · intro x hx
    refine ⟨fun i hi h=>hx (Or.inl (mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩)),fun i=>?_⟩
    by_contra hh
    exact hx (Or.inr (mem_iUnion.mpr ⟨i,hh⟩))

end MultiplicativeConvolutions.StationaryGoodPath
