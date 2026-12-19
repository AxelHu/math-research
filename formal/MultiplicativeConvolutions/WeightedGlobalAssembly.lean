import MultiplicativeConvolutions.OriginalMainMeasurable
import MultiplicativeConvolutions.GenuineWeightedBlocks
import MultiplicativeConvolutions.WeightedNeighborhood

/-! Original analytic projection theorem for a globally measurable representative. The countable first-success cylinders cover the original domain up to null addresses; no full-rate, open-cover or Fourier certificate is assumed. -/
noncomputable section
namespace MultiplicativeConvolutions.WeightedGlobalAssembly
open MultiplicativeConvolutions.WeightedCriterion MultiplicativeConvolutions.WeightedRankEndpoints
open MultiplicativeConvolutions.WeightedNeighborhood MultiplicativeConvolutions.GenuineWeightedBlocks
open MultiplicativeConvolutions.ScalarEntropyDimension
open Metric Topology
open MultiplicativeConvolutions.OriginalFullRankLocus MultiplicativeConvolutions.ProperRankHyperplanes
open MultiplicativeConvolutions.OriginalDensityCover
open Matrix
open scoped Matrix
open MultiplicativeConvolutions.RootClockCylinders MultiplicativeConvolutions.RepresentativeDiscard
open MultiplicativeConvolutions.OriginalLocalCylinderPartition
open MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.ActualDifferentialRows
open MultiplicativeConvolutions.CoordinateBallEnergy
open MultiplicativeConvolutions.GenuineTypicalBlocks MultiplicativeConvolutions.IntrinsicRetainedCalendar
open MultiplicativeConvolutions.ActualRenewalState
open scoped ENNReal
open Module
open MultiplicativeConvolutions.SourceClockBounds
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.IntegerGridMarginal
open Topology
open Filter
open MultiplicativeConvolutions.CanonicalRateParameters
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.ClockHaarDensity
open MeasureTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.BlockedSpareResampling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.ActualClockRescaling
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
    (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (b s : ∀ i,Fin (m i)→ℝ) (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (u v : ∀ i,Fin (m i)) (huv : ∀ i,u i≠v i) {h : ℕ} (hh : 1<h)

variable [DecidableEq I] {q : ℕ} [NeZero q]
def blockConclusion (h : ℕ) (hh : 1<h) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (hs : ∀ i j,0<abs (s i j))
    (F : (I→ℝ)→Fin q→ℝ) (Ω : Set (I→ℝ)) : Prop:=
  let sm:=fun i=>encodedSlope (h:=h) (s i)
  let ρ:=fun i=>encodedBlockMeasure h (μ i)
  let Src:=fun i=>blockedCoding (C i) (zero_lt_one.trans hh)
  let hq:=mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha
  let hmin:=fun i j=>block_time_min (s i) (hs i) (hA i) (h:=h) j
  localized (fun n=>key sm hq hmin n) (pathLaw ρ) (fun w=>eucl (F (point Src w))) (point Src ⁻¹' Ω)
variable [Nonempty I]
include hC in
theorem weighted_main (hs : ∀ i j,0<abs (s i j) ∧ abs (s i j)<1)
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(rawLaw (C i) (μ i)).support.Nontrivial)
    {Ω : Set (I→ℝ)} (hΩ : IsOpen Ω) (hcΩ : IsPreconnected Ω)
    (F : (I→ℝ)→Fin q→ℝ) (hF : AnalyticOnNhd ℝ F Ω) (hf : Measurable F) (hne : Ω.Nonempty)
    (hWeight : Condition hne F (fun i=>lowerDimension (rawLaw (C i) (μ i)))) :
    ((sourceLaw C μ).restrict Ω).map (fun y=>eucl (F y)) ≪volume ∧
    ∃ (a : ℝ) (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (h : ℕ) (hh : 1<h),
      blockConclusion C μ s h hh ha hA (fun i j=>(hs i j).1) F Ω := by
  obtain ⟨a,ha,hA,u,v,hgap,hlarge⟩:=genuine_weighted C μ b s hC hs hp hn hΩ hcΩ F hF (NeZero.pos q) hne hWeight
  obtain ⟨h,hh,hlarge⟩:=hlarge.exists
  obtain ⟨_,W,_,hW₀,_,hW⟩:=bounds s hs
  let ρ:=fun i=>encodedBlockMeasure h (μ i)
  let Src:=fun i=>blockedCoding (C i) (zero_lt_one.trans hh)
  let sm:=fun i=>encodedSlope (h:=h) (s i)
  let hq:=mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha
  let hmin:=fun i j=>block_time_min (s i) (fun j=>(hs i j).1) (hA i) (h:=h) j
  let D:=readoutRate (J:=Fin q) C μ s u v hh (fun i j=>(hs i j).1) ha hA (canonicalHaar sm)
  let O:=fun y=>eucl (F y)
  let Good (U : Set (I→ℝ)):=IsOpen U ∧ U⊆Ω ∧ ∀ (n : ℕ) (w : Path (fun i=>Fintype.card (Fin h→Fin (m i)))),
    let A:={y | key sm hq hmin n y=key sm hq hmin n w}
    (∀ y∈A,point Src y∈U) → hasDensity ((condition (pathLaw ρ) A).map (fun y=>O (point Src y)))
  let J:={U : Set (I→ℝ) // Good U}
  have huv : ∀ i,u i≠v i:=fun i he=>hgap i (by simp [pairGap,he])
  have hsrc : sourceLaw Src ρ=sourceLaw C μ:=by unfold sourceLaw;rw [funext (fun i=>blocked_rawLaw (C i) (zero_lt_one.trans hh) (μ i))]
  have hmass : ∀ᵐ x ∂sourceLaw C μ,x∈Ω → x∈⋃ U : J,U.val:=by
    filter_upwards [hlarge] with x hx hxΩ
    have hD : D (differentialMatrix F x)=q:=by rw [←matrix_agrees];exact (hx hxΩ).2
    obtain ⟨U,hU,hxU,hsub,hden⟩:=weighted_neighborhood C μ b s hC u v huv hh hs hp hn hgap ha hA hW₀ hW hΩ hcΩ F hF hf
      (perpendicular hne F _ (fun i=>coded_dimension_le_one (C i) (μ i)) hWeight) x ⟨hxΩ,rows_of_rank F (hx hxΩ).1⟩ hD
    exact Set.mem_iUnion.mpr ⟨⟨U,hU,hsub,hden⟩,hxU⟩
  have hpoint : (pathLaw ρ).map (point Src)=sourceLaw C μ:=(point_law Src ρ).trans hsrc
  rw [←hpoint] at hmass
  have hmain:=global_from_open Src ρ sm hq hmin (mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh)) hW₀)
    (fun i j=>block_time_max (s i) (fun j=>(hs i j).1) (hW i) j)
    (fun i j=>(ENNReal.toReal_pos_iff.mp (block_weight_positive (μ i) (hp i) j)).1)
    hΩ.measurableSet O (continuous_eucl.measurable.comp hf) (fun U : J=>U.val) (fun j=>j.property.1) (fun j=>j.property.2.1)
    (ae_of_ae_map (TrueCylinderGeometry.point_continuous Src).measurable.aemeasurable hmass) (fun j=>j.property.2.2)
  exact ⟨hsrc ▸ hmain.1,a,ha,hA,h,hh,hmain.2⟩
end MultiplicativeConvolutions.WeightedGlobalAssembly
