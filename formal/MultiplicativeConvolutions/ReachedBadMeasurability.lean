import MultiplicativeConvolutions.ActualCylinderFourierException
/-! The exceptional set remains Borel for an address-dependent reached state. Its finite range is used to avoid joint continuity assumptions on the state. -/
noncomputable section
namespace MultiplicativeConvolutions.ReachedBadMeasurability
open MeasureTheory Set
open MultiplicativeConvolutions.CanonicalSpareDecay MultiplicativeConvolutions.AnnularEventMeasurability
open MultiplicativeConvolutions.StateDiagonalEquivalence MultiplicativeConvolutions.ActualBoundedFinalStates
open MultiplicativeConvolutions.ActualDifferentialRows MultiplicativeConvolutions.CanonicalBlockModel
open MultiplicativeConvolutions.ActualClockRescaling MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.BlockedAffineCoding MultiplicativeConvolutions.BlockLabelMultiplicity
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.SourceClockBounds MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.CanonicalRateParameters MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.OriginalLocalCylinderPartition MultiplicativeConvolutions.TrueCylinderGeometry
open MultiplicativeConvolutions.CompactSubsystemCoding
theorem finite_choice {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace J] [MeasurableSingletonClass J]
    (T : Finset J) (c : X→J) (hc : Measurable c) (hT : ∀ x,c x∈T) (f : X→Y) (hf : Measurable f)
    (B : J→Set Y) (hB : ∀ j∈T,MeasurableSet (B j)) : MeasurableSet {x | f x∈B (c x)} := by
  classical
  have he : {x | f x∈B (c x)}=⋃ j∈T,(c ⁻¹' {j})∩f ⁻¹' B j := by
    ext x
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff,exists_prop]
    exact ⟨fun h=>⟨c x,hT x,rfl,h⟩,fun ⟨_,_,he,h⟩=>he ▸ h⟩
  rw [he]
  exact T.measurableSet_biUnion (fun j hj=>(hc (measurableSet_singleton _)).inter (hf (hB j hj)))
variable {I : Type*} [Fintype I] [DecidableEq I] {m : I→ℕ} [∀ i,NeZero (m i)] {h q : ℕ}
set_option maxHeartbeats 700000 in
theorem actual_bad_measurable (b s : ∀ i,Fin (m i)→ℝ) (u v : ∀ i,Fin (m i)) (hh : 1<h)
    (hs : ∀ i j,0<abs (s i j)) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hK : IsClosed K) (hKΩ : K⊆Ω) (F : (I→ℝ)→Fin q→ℝ) (hF : AnalyticOnNhd ℝ F Ω)
    (W l k T : ℝ) (z : State I) : MeasurableSet (bad b s u v hh W K F l k T z) := by
  by_cases hz : valid W z
  · rw [bad,dif_pos hz];apply measurable_swap
    exact measurable_annularEvent _ (fun i j=>blockSlope_ne_zero (s i) (hs i) (decode j))
      (mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha)
      (fun i j=>block_time_min (s i) (hs i) (hA i) (h:=h) j) _ _ hΩ hK hKΩ _
      (fun i j=>(differentialMatrix_analytic hF i j).continuousOn) _ _ _ _
  · rw [bad,dif_neg hz];exact MeasurableSet.empty
omit [DecidableEq I] in
theorem root_select {m' : I→ℕ} {E : I→Set ℝ} (C : ∀ i,CodingData (E i) (m' i))
    (s : ∀ i,Fin (m' i)→ℝ) (hs : ∀ i j,0<abs (s i j)) {a W : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (hW₀ : 0≤W) (hW : ∀ i j,clockDuration (s i) j≤W)
    {Y : Type*} [MeasurableSpace Y] (B : State I→Set ((I→ℝ)×Y)) (hB : ∀ c,MeasurableSet (B c))
    (t : ℝ) (ht : 0≤t) :
    MeasurableSet {p : Path m'×Y | (point C p.1,p.2)∈B (advance s ha hA t (origin I) p.1)} :=
  finite_choice (allowed s t a W) _ ((measurable_advance s ha hA t).comp (measurable_const.prodMk measurable_fst))
    (fun p=>actual_allowed s hs ha hA hW₀ hW t ht p.1) _ (((point_continuous C).measurable.comp measurable_fst).prodMk measurable_snd)
    B (fun j _=>hB j)
end MultiplicativeConvolutions.ReachedBadMeasurability
