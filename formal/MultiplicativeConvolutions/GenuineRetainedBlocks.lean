import MultiplicativeConvolutions.GenuineTypicalBlocks
import MultiplicativeConvolutions.IntrinsicRetainedCalendar
import MultiplicativeConvolutions.CanonicalLargeBlocks
import MultiplicativeConvolutions.OriginalTypicalDifferential

/-! Glue Sections 4 and 5 using the same genuine original systems, their selected nonzero spare translations, actual block probabilities and the actual canonical intrinsic rate on the Frechet differential. -/
noncomputable section
namespace MultiplicativeConvolutions.GenuineRetainedBlocks
open MultiplicativeConvolutions.GenuineTypicalBlocks MultiplicativeConvolutions.IntrinsicRetainedCalendar
open MultiplicativeConvolutions.IndependentCalendarPosterior MultiplicativeConvolutions.CalendarGeometryHit
open MultiplicativeConvolutions.ActualRenewalState MultiplicativeConvolutions.ActualBoundedFinalStates
open MultiplicativeConvolutions.ActualFreshCalendarAverage MultiplicativeConvolutions.ClockMatrixObservations
open scoped ENNReal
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





variable {J : Type*} [Fintype J]
include hC in
theorem original_retained {a W : ℝ} (ha₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j)
    (hs : ∀ i j,0<abs (s i j)) (hp : ∀ i j,0<μ i {j}) (hW : ∀ i j,clockDuration (s i) j≤W)
    (B : ℕ) (K : Set (Budget (J:=J) (fun i=>canonicalCoding (C i) (u i) (v i) hh) B))
    (hK : IsCompact K) (β : ℝ) (hβ : 0≤β)
    (hhigh : ∀ P∈K,β < readoutRate C μ s u v hh hs ha₀ ha (canonicalHaar (fun i=>encodedSlope (h:=h) (s i))) P.val) :
    let ρ:=fun i=>encodedBlockMeasure h (μ i)
    let g:=fun i=>observed (s i) (u i) (v i) hh
    let S:=fun i=>canonicalCoding (C i) (u i) (v i) hh
    let sm:=fun i=>encodedSlope (h:=h) (s i)
    let hq:=mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha₀
    let hmin:=fun i j=>block_time_min (s i) (hs i) (ha i) (h:=h) j
    let κ:=productPosterior (fun p : I×ℕ=>ρ p.1) (fun p=>g p.1)
    ∃ A c : ℝ,0<A ∧ 0<c ∧ ∀ {R t : ℝ},1≤R→0≤t→∀ x,∀ P∈K,
      ∃ G : Set (Flat (fun i=>Letter (s i) (u i) (v i) hh)×Letters (fun i=>Fintype.card (Fin h→Fin (m i)))),
        MeasurableSet G ∧ (∫⁻ cal,κ cal {w | (cal,w)∉G} ∂calLaw ρ g).toReal≤A*R^(-c) ∧
        ∀ cal,∀ y : J→ℝ,
          ((κ cal).restrict {w | (cal,w)∈G}).map (obs P.val S (advance sm hq hmin t (origin I) x))
            {z | coordinateHit (Real.log R) y z}≤ENNReal.ofReal (R^(-β)) := by
  intro ρ g S sm hq hmin κ
  let p:=fun i=>blockWeight (μ i) h
  let e:=fun i=>labelTime (s i) (u i) (v i) hh
  let σ (i) (y : Letter (s i) (u i) (v i) hh):=y.val.1
  let bm:=fun i j=>encodedShift (C i) (pick (u i) (v i) hh j)
  let H:=canonicalHaar sm
  have hE (i y) : (h:ℝ)*a≤e i y:=label_time_min (s i) (u i) (v i) hh (hs i) (ha i) y
  have hM (i : I) : ∃ z : BlockCode (m i) h,∀ j,clockDuration (sm i) j≤clockDuration (sm i) z := by
    obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ (clockDuration (sm i)) Finset.univ_nonempty
    exact ⟨z,fun j=>hz j (Finset.mem_univ _)⟩
  choose z hz using hM
  exact true_retained S B ρ g sm (fun i j=>blockSlope_ne_zero (s i) (hs i) (decode j)) e σ
    (fun _ _=>rfl) (fun _ _=>rfl) hq hmin hE bm
    (fun i j x=>canonical_affine (C i) (b i) (s i) (hC i) (u i) (v i) hh j x)
    z hz p (fun i j=>block_weight_positive (μ i) (hp i) j) (fun i=>block_weight_sum (μ i) h)
    (fun i j=>block_measure_weight (μ i) j) H (fun i j=>block_time_max (s i) (hs i) (hW i) j)
    K hK β hβ hhigh
end MultiplicativeConvolutions.GenuineRetainedBlocks
