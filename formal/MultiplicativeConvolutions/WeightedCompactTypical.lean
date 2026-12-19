import MultiplicativeConvolutions.CompactTypicalReadout
import MultiplicativeConvolutions.WeightedFailureNull
/-! Localized almost sure full intrinsic image rate under the weighted rank/entropy dichotomy. -/
noncomputable section
namespace MultiplicativeConvolutions.WeightedCompactTypical
open MultiplicativeConvolutions.WeightedFailureNull
open Filter MeasureTheory Set Topology ProbabilityTheory
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.SignedClockGroup
open scoped Classical ENNReal BigOperators BoundedContinuousFunction

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
    {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    [∀ i,NeZero (m i)] (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (s : ∀ i,Fin (m i)→ℝ) (hs₀ : ∀ i j,0 < |s i j|)
    (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) {δ : ℝ} (hδ : 0<δ)
    (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)
    (b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (maxLetter : ∀ i,Fin (m i)) (hMax : ∀ i j,clockDuration (s i) j≤clockDuration (s i) (maxLetter i))
    (p : ∀ i,Fin (m i)→ℝ) (hp : ∀ i j,0<p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j)) (H : Measure (clockGroup s)) [H.IsAddHaarMeasure]
    {W : ℝ} (hW : ∀ i j,clockDuration (s i) j≤W)

open MultiplicativeConvolutions.IntrinsicPrefixRate

open MultiplicativeConvolutions.OriginalAffineExtraPrecision

open Module

open MultiplicativeConvolutions.CompactProjectionParameters
open MultiplicativeConvolutions.CoordinateProjectionParameters

open scoped InnerProductSpace

open MultiplicativeConvolutions.EuclideanRankTest

open MultiplicativeConvolutions.CompactSubtypeTransfer
open MultiplicativeConvolutions.IntrinsicDimensionUpper
set_option maxHeartbeats 1600000 in
include hMaps hs₀ hde hs hδ hD hE hMax hp hp1 hμ hW in
theorem compact_weighted_readout {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (K : Set Y) (hK : IsCompact K)
    (A : Y→EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) (hA : ContinuousOn A K)
    (r : ℕ) (hj : Fintype.card J=r) (hbad : ν {x∈K | rankN (A x)≠r}=0)
    (hSplit : ∀ l : Fin r,∃ F : Submodule ℝ (EuclideanSpace ℝ I)→Prop,∃ α D M : ℝ,0<α ∧ 0<D ∧
      (∀ U,F U→∀ t,0<t→t<1→ν.real {x∈K | |opTest l.val ((A x).comp U.starProjection)|≤t}≤D*t^α) ∧
      (∀ U,¬F U→∀ n : ℕ,((r:ℝ)-(l.val:ℝ))*n-M≤originalJn C μ g s e hδ hE p H (readMatrix Uᗮ.starProjection) 0 n)) :
    ν {x∈K | intrinsic C μ g s e hδ hE p H (readMatrix (A x))≠r}=0:=by
  classical
  let S : Set K := {x | rankN (A x.val)=r ∧ intrinsic C μ g s e hδ hE p H (readMatrix (A x.val))<r}
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hm := hK.isClosed.measurableSet
  have hfail := compact_weighted_failure_null C μ g s hs₀ e σ hde hs hδ hD hE b hMaps maxLetter hMax p hp hp1 hμ H hW
    (ν.comap ((↑) : K→Y)) univ S isCompact_univ (subset_univ _) (fun x : K=>A x.val) hA.restrict r
    (fun _ hx=>hx.1) (fun _ hx=>hx.2) (fun i=>by
      obtain ⟨f,a,D,M,ha,hD,hw,he⟩:=hSplit i
      refine ⟨f,a,D,M,ha,hD,fun U hU u hu hu'=>?_,he⟩
      rw [subtype_real ν hm (fun x=> |opTest i.val ((A x).comp U.starProjection)|≤u)]
      exact hw U hU u hu hu')
  change (ν.comap ((↑) : K→Y)) {x | rankN (A x.val)=r ∧ intrinsic C μ g s e hδ hE p H (readMatrix (A x.val))<r}=0 at hfail
  rw [subtype_mass ν hm (fun x=>rankN (A x)=r ∧ intrinsic C μ g s e hδ hE p H (readMatrix (A x))<r)] at hfail
  refine measure_mono_null ?_ (measure_union_null hbad hfail)
  rintro x ⟨hx,hn⟩
  by_cases hfull : rankN (A x)=r
  · right;refine ⟨hx,hfull,lt_of_le_of_ne ?_ hn⟩
    simpa only [hj] using intrinsic_le_target_dimension C μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW (readMatrix (A x))
  · left;exact ⟨hx,hfull⟩

end MultiplicativeConvolutions.WeightedCompactTypical
