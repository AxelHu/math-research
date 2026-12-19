import MultiplicativeConvolutions.GenuineTypicalBlocks
import MultiplicativeConvolutions.WeightedProjectedRate
import MultiplicativeConvolutions.WeightedTypicalDifferential
import MultiplicativeConvolutions.WeightedRankEndpoints
import MultiplicativeConvolutions.ScalarEntropyDimension
/-! Choose a single sufficiently long canonical block for all projected subspaces, and obtain the weighted typical entropy and full rank conclusions on the genuine product self-similar measure. -/
noncomputable section
namespace MultiplicativeConvolutions.GenuineWeightedBlocks
open MultiplicativeConvolutions.GenuineTypicalBlocks MultiplicativeConvolutions.WeightedProjectedRate
open MultiplicativeConvolutions.WeightedTypicalDifferential MultiplicativeConvolutions.WeightedRankEndpoints
open MultiplicativeConvolutions.WeightedCriterion MultiplicativeConvolutions.ScalarEntropyDimension
open MultiplicativeConvolutions.TubeRankStability MultiplicativeConvolutions.EuclideanRankTest
open MultiplicativeConvolutions.CompactProjectionParameters
open MultiplicativeConvolutions.CanonicalLargeBlocks
open MultiplicativeConvolutions.SourceClockBounds MultiplicativeConvolutions.AnalyticActualDifferential
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.IntegerGridMarginal
open Topology
open Filter
open MultiplicativeConvolutions.OriginalFiniteDepthPreservation
open MultiplicativeConvolutions.CanonicalRateParameters
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.ClockHaarDensity
open MeasureTheory
open MultiplicativeConvolutions.BlockLabelMultiplicity
open MultiplicativeConvolutions.CanonicalBlockModel
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.BlockedSpareResampling
open MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.ActualClockRescaling
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
    (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (b s : ∀ i,Fin (m i)→ℝ) (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (u v : ∀ i,Fin (m i)) (huv : ∀ i,u i≠v i) {h : ℕ} (hh : 1<h)

variable {r : ℕ}
include hC in
theorem genuine_weighted (hs : ∀ i j,0<abs (s i j) ∧ abs (s i j)<1)
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(rawLaw (C i) (μ i)).support.Nontrivial)
    {Ω : Set (I→ℝ)} (hΩ : IsOpen Ω) (hcΩ : IsPreconnected Ω) (F : (I→ℝ)→Fin r→ℝ) (hF : AnalyticOnNhd ℝ F Ω)
    (hr : 0<r) (hne : Ω.Nonempty)
    (hWeight : Condition hne F (fun i=>lowerDimension (rawLaw (C i) (μ i)))) :
    ∃ (a : ℝ) (ha₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j) (u v : ∀ i,Fin (m i)),
      (∀ i,pairGap (b i) (s i) (u i) (v i)≠0) ∧ ∀ᶠ h : ℕ in atTop,∃ hh : 1<h,
      let D := readoutRate (J:=Fin r) C μ s u v hh (fun i j=>(hs i j).1) ha₀ ha (canonicalHaar (fun i=>encodedSlope (h:=h) (s i)))
      ∀ᵐ x ∂Measure.pi (fun i=>rawLaw (C i) (μ i)),x∈Ω→ rankN (actual F x)=r ∧ D (readMatrix (actual F x))=r :=by
  let total:=∑ i,lowerDimension (rawLaw (C i) (μ i))
  obtain ⟨a,ha₀,ha,u,v,hgap,_⟩:=choose_genuine_blocks C μ b s hC hs hp (fun i=>two_paths C μ i (hn i))
    (show total-1<total by linarith)
  obtain ⟨_,W,_,_,_,hW⟩:=bounds s hs
  obtain ⟨γ,hγ₀,hγ⟩:=uniform_gap hne F _ hWeight
  refine ⟨a,ha₀,ha,u,v,hgap,?_⟩
  filter_upwards [(vanishing_block_cost m a).eventually (gt_mem_nhds hγ₀),eventually_gt_atTop 1] with h hsmall hh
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
  let w:=fun i=>lowerDimension (rawLaw (C i) (μ i))
  have hdim (i) : w i≤1:=coded_dimension_le_one (C i) (μ i)
  have top:=top_rank hne F w hdim hWeight
  have hUV (i) : u i≠v i:=fun he=>hgap i (by simp [pairGap,he])
  have hproject:=weighted_projected_rate C μ b s hC u v hUV hh (fun i j=>(hs i j).1) hp ha₀ ha hW H
  apply typical_weighted S ρ G sm (fun i j=>blockSlope_ne_zero (s i) (fun j=>(hs i j).1) (decode j)) e σ
    (fun _ _=>rfl) (fun _ _=>rfl) hq (fun i j=>block_time_min (s i) (fun j=>(hs i j).1) (ha i) j) hE
    bm (fun i j x=>canonical_affine (C i) (b i) (s i) (hC i) (u i) (v i) hh j x)
    z hz p (fun i j=>block_weight_positive (μ i) (hp i) j) (fun i=>block_weight_sum (μ i) h)
    (fun i j=>block_measure_weight (μ i) j) H (fun i j=>block_time_max (s i) (fun j=>(hs i j).1) (hW i) j)
    E C μ hp b s hC hs hn hΩ hcΩ F hF r hr (Fintype.card_fin r) top
  intro l U hf
  obtain ⟨x,hx,he⟩:=rank_attains hne F U
  have hu:=(opTest_zero_iff l.val _).mp (hf x hx)
  rw [restriction_rank] at hu
  change rankAt F x U≤l.val at hu
  have hmax : maxRank hne F U≤l.val:=he ▸ hu
  have hg:=hγ U (hmax.trans_lt l.isLt)
  have hd:=hproject U
  change L w U≤_+pricePerBlock m h/((h:ℝ)*a) at hd
  change (r:ℝ)-l.val < projectedRate C μ s u v hh (readMatrix Uᗮ.starProjection) (fun i j=>(hs i j).1) ha₀ ha H
  have hl' : (maxRank hne F U:ℝ)≤l.val:=by exact_mod_cast hmax
  linarith only [hg,hl',hd,hsmall]
end MultiplicativeConvolutions.GenuineWeightedBlocks
