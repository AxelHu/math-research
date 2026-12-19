import MultiplicativeConvolutions.CanonicalLargeBlocks
import MultiplicativeConvolutions.OriginalTypicalDifferential

/-! Glue Sections 4 and 5 using the same genuine original systems, their selected nonzero spare translations, actual block probabilities and the actual canonical intrinsic rate on the Frechet differential. -/
noncomputable section
namespace MultiplicativeConvolutions.GenuineTypicalBlocks
open Module
open MultiplicativeConvolutions.OriginalIdentityPreservation
open MultiplicativeConvolutions.OriginalTypicalDifferential
open MultiplicativeConvolutions.CanonicalLargeBlocks
open MultiplicativeConvolutions.SourceClockBounds
open MultiplicativeConvolutions.AnalyticActualDifferential
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.CanonicalStationaryPreservation
open MultiplicativeConvolutions.IntegerGridMarginal
open MultiplicativeConvolutions.EntropyDepthBudget
open MultiplicativeConvolutions.IntrinsicPrefixRate
open MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower
open Topology
open Filter
open MultiplicativeConvolutions.OriginalFiniteDepthPreservation
open MultiplicativeConvolutions.OriginalGridEntropy
open MultiplicativeConvolutions.RawPhysicalGridGap
open MultiplicativeConvolutions.CanonicalRateParameters
open MultiplicativeConvolutions.HaarStateColumnBudget
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.SignedClockGroup
open MeasureTheory
open MultiplicativeConvolutions.ActualBlockPrefixCost
open MultiplicativeConvolutions.ActualBlockSmallLabelCost
open MultiplicativeConvolutions.FixedPriorMeanGap
open MultiplicativeConvolutions.FixedPosteriorMeanGap
open MultiplicativeConvolutions.IdentityMatrixBudget
open MultiplicativeConvolutions.IdentityFullPrefixEntropy
open MultiplicativeConvolutions.BlockLabelMultiplicity
open MultiplicativeConvolutions.CanonicalBlockModel
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.BlockedSpareResampling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
    (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (b s : ∀ i,Fin (m i)→ℝ) (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (u v : ∀ i,Fin (m i)) (huv : ∀ i,u i≠v i) {h : ℕ} (hh : 1<h)




omit [Fintype I] in
theorem two_paths (i : I) (h : (rawLaw (C i) (μ i)).support.Nontrivial) :
    ∃ w w',(C i).code w≠(C i).code w' := by
  by_contra! H
  let w₀ : ℕ→Fin (m i) := fun _=>0
  let c := (C i).code w₀
  have he : (C i).code=fun _=>c := funext (fun w=>H w w₀)
  have hz : rawLaw (C i) (μ i)=Measure.dirac c := by
    change (law (μ i)).map (C i).code=_
    rw [he,Measure.map_const,measure_univ,one_smul]
  rw [hz] at h
  have hsub : (Measure.dirac c).support⊆{c} := Measure.support_subset_of_isClosed isClosed_singleton (by simp)
  exact Set.not_nontrivial_singleton (h.mono hsub)

variable {J : Type*} [Fintype J]
def readoutRate (hs : ∀ i j,0 < abs (s i j)) {a : ℝ} (ha₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j)
    (H : Measure (clockGroup (fun i=>encodedSlope (h:=h) (s i)))) (P : J→I→ℝ) : ℝ :=
  intrinsic (fun i=>canonicalCoding (C i) (u i) (v i) hh) (fun i=>encodedBlockMeasure h (μ i))
    (fun i=>observed (s i) (u i) (v i) hh) (fun i=>encodedSlope (h:=h) (s i))
    (fun i=>labelTime (s i) (u i) (v i) hh) (mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh)) ha₀)
    (fun i y=>label_time_min (s i) (u i) (v i) hh (hs i) (ha i) y) (fun i=>blockWeight (μ i) h) H P

include hC in
theorem genuine_typical (hs : ∀ i j,0<abs (s i j) ∧ abs (s i j)<1)
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(rawLaw (C i) (μ i)).support.Nontrivial)
    {Ω : Set (I→ℝ)} (hΩ : IsOpen Ω) (hcΩ : IsPreconnected Ω) (F : (I→ℝ)→J→ℝ) (hF : AnalyticOnNhd ℝ F Ω)
    (r : ℕ) (hr : 0<r) (hj : Fintype.card J=r) (hk : r≤Fintype.card I)
    (hRank : ∀ U : Submodule ℝ (EuclideanSpace ℝ I),∃ x∈Ω,
      finrank ℝ (LinearMap.range ((actual F x).toLinearMap.domRestrict U))=min r (finrank ℝ U))
    (hDim : (r:ℝ)<∑ i,lowerDimension (rawLaw (C i) (μ i))) :
    ∃ (a : ℝ) (ha₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j) (u v : ∀ i,Fin (m i)),
      (∀ i,pairGap (b i) (s i) (u i) (v i)≠0) ∧ ∀ᶠ h : ℕ in atTop,∃ hh : 1<h,
      let D := readoutRate (J:=J) C μ s u v hh (fun i j=>(hs i j).1) ha₀ ha (canonicalHaar (fun i=>encodedSlope (h:=h) (s i)))
      ∀ᵐ x ∂Measure.pi (fun i=>rawLaw (C i) (μ i)),x∈Ω→D (readMatrix (actual F x))=r := by
  obtain ⟨a,ha₀,ha,u,v,hgap,hlarge⟩ := choose_genuine_blocks C μ b s hC hs hp (fun i=>two_paths C μ i (hn i)) hDim
  obtain ⟨_,W,_,_,_,hW⟩ := bounds s hs
  refine ⟨a,ha₀,ha,u,v,hgap,?_⟩
  filter_upwards [hlarge] with h hh'
  obtain ⟨hh,hid⟩ := hh'
  refine ⟨hh,?_⟩
  let sm := fun i=>encodedSlope (h:=h) (s i)
  let S := fun i=>canonicalCoding (C i) (u i) (v i) hh
  let G := fun i=>observed (s i) (u i) (v i) hh
  let ρ := fun i=>encodedBlockMeasure h (μ i)
  let p := fun i=>blockWeight (μ i) h
  let e := fun i=>labelTime (s i) (u i) (v i) hh
  let σ (i) (y : Letter (s i) (u i) (v i) hh) := y.val.1
  let bm := fun i j=>encodedShift (C i) (pick (u i) (v i) hh j)
  let H := canonicalHaar sm
  have hq := mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha₀
  have hE (i y) : (h:ℝ)*a≤e i y := label_time_min (s i) (u i) (v i) hh (fun j=>(hs i j).1) (ha i) y
  have hM (i : I) : ∃ z : BlockCode (m i) h,∀ j,clockDuration (sm i) j≤clockDuration (sm i) z := by
    obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ (clockDuration (sm i)) Finset.univ_nonempty
    exact ⟨z,fun j=>hz j (Finset.mem_univ _)⟩
  choose z hz using hM
  exact typical_differential S ρ G sm (fun i j=>blockSlope_ne_zero (s i) (fun j=>(hs i j).1) (decode j)) e σ
    (fun _ _=>rfl) (fun _ _=>rfl) hq (fun i j=>block_time_min (s i) (fun j=>(hs i j).1) (ha i) j) hE
    bm (fun i j x=>canonical_affine (C i) (b i) (s i) (hC i) (u i) (v i) hh j x)
    z hz p (fun i j=>block_weight_positive (μ i) (hp i) j) (fun i=>block_weight_sum (μ i) h)
    (fun i j=>block_measure_weight (μ i) j) H (fun i j=>block_time_max (s i) (fun j=>(hs i j).1) (hW i) j)
    E C μ hp b s hC hs hn hΩ hcΩ F hF r hr hj hk hRank hid
end MultiplicativeConvolutions.GenuineTypicalBlocks
