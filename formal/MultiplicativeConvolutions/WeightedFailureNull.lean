import MultiplicativeConvolutions.SublevelEntropyContradiction
import MultiplicativeConvolutions.WeightedTubeExclusion

/-! The exact Section 4 incidence and grid decoder now force a contradiction if every plane has either a uniform analytic test or a uniform natural entropy lower bound at the deficit slope. The output entropy integer deficit supplies strictness, without an identity-dimension assumption. -/
noncomputable section
namespace MultiplicativeConvolutions.WeightedFailureNull
open MultiplicativeConvolutions.WeightedTubeExclusion
open Filter MeasureTheory Set Topology ProbabilityTheory
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.OriginalEntropyUniformLower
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

open MultiplicativeConvolutions.CompactDeficitIncidence
open MultiplicativeConvolutions.CompactProjectionParameters
open MultiplicativeConvolutions.CoordinateProjectionParameters

open MultiplicativeConvolutions.UniversalWordPairs
open MultiplicativeConvolutions.CalendarInformationBounds

open MultiplicativeConvolutions.IncidenceEntropyReduction
open MultiplicativeConvolutions.WordTailError
open scoped InnerProductSpace

open MultiplicativeConvolutions.CommonAnalyticScale
open MultiplicativeConvolutions.EuclideanRankTest

set_option maxHeartbeats 1600000 in
include hMaps hs₀ hde hs hδ hD hE hMax hp hp1 hμ hW in
theorem compact_weighted_failure_null {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (K S : Set Y) (hK : IsCompact K) (hSK : S⊆K)
    (A : Y→EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) (hA : Continuous A) (r : ℕ)
    (hFull : ∀ x∈S,rankN (A x)=r) (hFail : ∀ x∈S,intrinsic C μ g s e hδ hE p H (readMatrix (A x))<r)
    (hSplit : ∀ l : Fin r,∃ F : Submodule ℝ (EuclideanSpace ℝ I)→Prop,∃ α D M : ℝ,0<α ∧ 0<D ∧
      (∀ U,F U→∀ t,0<t→t<1→ν.real {x∈K | |opTest l.val ((A x).comp U.starProjection)|≤t}≤D*t^α) ∧
      (∀ U,¬F U→∀ n : ℕ,((r:ℝ)-(l.val:ℝ))*n-M≤originalJn C μ g s e hδ hE p H (readMatrix Uᗮ.starProjection) 0 n)) : ν S=0:=by
  by_contra hS
  choose F α D M hα hPosD Hsub Hent using hSplit
  let β:=pairBeta m δ hδ
  have hβ : 0<β:=pairBeta_pos m δ hδ
  obtain ⟨a,ha,hscale⟩:=common_scale r (Fintype.card I) β hβ.le α hα
  obtain ⟨l,q,N,hl,hq,lam,hPr,hcar,hmar,_,hbad⟩:=deficit_tube_reduction C μ g s hs₀ e σ hde hs hδ hD hE b hMaps maxLetter hMax p hp hp1 hμ H hW
    ν K S hK hSK hS A hA r a (a+2) (by positivity) (by linarith) hFull hFail
  letI : IsProbabilityMeasure lam:=hPr
  let j : Fin r:=⟨l,hl⟩
  have hno:=excludes_family ν K _ hK A hA.continuousOn _ _ _ l N q β a hβ.le lam hcar hmar
    (F j) (α j) (D j) (hα j) (hPosD j) (hscale j) (Hsub j)
  let cost:=Real.log (5^(Fintype.card I):ℕ)
  have hlim : Tendsto (fun n : ℕ=>wordBudget m δ n*Real.exp (-(n:ℝ))/n+(cost+M j)/n) atTop (𝓝 0):=by
    simpa only [add_zero] using (wordTail_negligible m δ hδ).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(cost+M j)/(n:ℝ)) atTop (𝓝 0))
  have hgap : 0<(r:ℝ)-l-q:=by linarith only [hq]
  obtain ⟨n,⟨U,ht,hup⟩,hh,hsmall,hn⟩:=(hbad.and (hno.and ((hlim.eventually (gt_mem_nhds hgap)).and (eventually_gt_atTop (0:ℕ))))).exists
  have hlo:=Hent j U (fun hf=>hh U hf ht) n
  have hnn : 0<(n:ℝ):=Nat.cast_pos.mpr hn
  rw [←add_div,div_lt_iff₀ hnn] at hsmall
  change ((r:ℝ)-l)*n-M j≤_ at hlo
  change _≤(q:ℝ)*n+cost+wordBudget m δ n*Real.exp (-(n:ℝ)) at hup
  nlinarith only [hlo,hup,hsmall]
end MultiplicativeConvolutions.WeightedFailureNull
