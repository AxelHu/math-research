import MultiplicativeConvolutions.OriginalTypicalDifferential
import MultiplicativeConvolutions.WeightedCompactTypical
import MultiplicativeConvolutions.ProjectionWitnessFamilies
/-! Weighted Section 4 typical derivative theorem for the original independently coded heterogeneous affine source. Both full differential rank and full intrinsic entropy rate hold on the analytic domain. -/
noncomputable section
namespace MultiplicativeConvolutions.WeightedTypicalDifferential
open MultiplicativeConvolutions.WeightedCompactTypical MultiplicativeConvolutions.ProjectionWitnessFamilies
open MultiplicativeConvolutions.OriginalCompactTests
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

open Module

open MultiplicativeConvolutions.CompactProjectionParameters
open MultiplicativeConvolutions.CoordinateProjectionParameters

open scoped InnerProductSpace

open MultiplicativeConvolutions.EuclideanRankTest

open MultiplicativeConvolutions.SublevelZeroRank
open MultiplicativeConvolutions.CompactSubtypeTransfer
open MultiplicativeConvolutions.AnalyticActualDifferential
open MultiplicativeConvolutions.OriginalSourceSupport
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.CodedPolynomialExclusions
set_option maxHeartbeats 1800000 in
include hMaps hs₀ hde hs hδ hD hE hMax hp hp1 hμ hW in
theorem typical_weighted {m₀ : I→ℕ} [∀ i,NeZero (m₀ i)] (E₀ : I→Set ℝ) (S : ∀ i,CodingData (E₀ i) (m₀ i))
    (ρ : ∀ i,Measure (Fin (m₀ i))) [∀ i,IsProbabilityMeasure (ρ i)] (hw₀ : ∀ i j,0<ρ i {j})
    (b₀ s₀ : ∀ i,Fin (m₀ i)→ℝ) (hS : ∀ i j z,((S i).S j).map z=b₀ i j+s₀ i j*z)
    (hs₀' : ∀ i j,0 < abs (s₀ i j) ∧ abs (s₀ i j)<1) (hn : ∀ i,(rawLaw (S i) (ρ i)).support.Nontrivial)
    {Ω : Set (I→ℝ)} (hΩ : IsOpen Ω) (hcΩ : IsPreconnected Ω)
    (F : (I→ℝ)→J→ℝ) (hF : AnalyticOnNhd ℝ F Ω)
    (r : ℕ) (hr : 0<r) (hj : Fintype.card J=r)
    (hTop : ∃ x∈Ω,rankN (actual F x)=r)
    (hRate : ∀ l : Fin r,∀ U : Submodule ℝ (EuclideanSpace ℝ I),
      (∀ x∈Ω,opTest l.val ((actual F x).comp U.starProjection)=0) →
      (r:ℝ)-l.val < intrinsic C μ g s e hδ hE p H (readMatrix Uᗮ.starProjection)) :
    ∀ᵐ x ∂(Measure.pi (fun i=>rawLaw (S i) (ρ i))),x∈Ω→
      rankN (actual F x)=r ∧ intrinsic C μ g s e hδ hE p H (readMatrix (actual F x))=r:=by
  classical
  let ν := Measure.pi (fun i=>rawLaw (S i) (ρ i))
  haveI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i=>rawLaw (S i) (ρ i))))
  have hi (i) : (centeredLaw (S i) (ρ i)).support.Infinite :=
    centered_infinite_of_original (S i) (ρ i) (b₀ i) (s₀ i) (hS i) (hw₀ i) (hs₀' i) (hn i)
  obtain ⟨a,B₀,ha,hB₀,hmin,hmax⟩ := SourceClockBounds.bounds s₀ hs₀'
  have hcompact (K : Set (I→ℝ)) (hK : IsCompact K) (hKΩ : K⊆Ω) :
      ν {x∈K | rankN (actual F x)≠r}=0:=by
    let l:=r-1
    have he : l+1=r:=by change r-1+1=r;omega
    let T : Set (EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I):={1}
    have hNZ (P) (hP : P∈T) : ∃ x∈Ω,opTest l ((actual F x).comp P)≠0:=by
      obtain ⟨x,hx,hrank⟩:=hTop
      have heP : P=1:=hP
      refine ⟨x,hx,fun hz=>?_⟩
      have h₁:=(opTest_zero_iff l _).mp hz
      rw [heP,show (1 : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)=ContinuousLinearMap.id ℝ _ from rfl,ContinuousLinearMap.comp_id,hrank] at h₁
      omega
    obtain ⟨α,M,hα,_,hf⟩:=original_compact_tests E₀ S ρ hi b₀ s₀ hS (fun i j=>(hs₀' i j).1)
      ha hmin hB₀ hmax hΩ hcΩ hK hKΩ (actual F) (actual_analytic_entries F hF) l T isCompact_singleton hNZ
    have hb:=bad_rank_null ν K (actual F) l (hj.trans he.symm) α M hα
      (fun t ht ht'=>by simpa only [show (1 : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)=ContinuousLinearMap.id ℝ _ from rfl,ContinuousLinearMap.comp_id] using hf 1 (mem_singleton _) t ht ht')
    simpa only [hj] using hb
  have hR :=open_null_of_compact_null ν hΩ (fun x=>rankN (actual F x)≠r) hcompact
  have hglobal:=open_null_of_compact_null ν hΩ (fun x=>intrinsic C μ g s e hδ hE p H (readMatrix (actual F x))≠r)
    (fun K hK hKΩ=>by
      apply compact_weighted_readout C μ g s hs₀ e σ hde hs hδ hD hE b hMaps maxLetter hMax p hp hp1 hμ H hW
        ν K hK (actual F) ((actual_continuousOn F hF).mono hKΩ) r hj (hcompact K hK hKΩ)
      intro l
      obtain ⟨T,hT,hNZ,M,hM⟩:=ProjectionWitnessFamilies.split C μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW
        Ω (actual F) l.val ((r:ℝ)-l.val) (sub_nonneg.mpr (by exact_mod_cast l.isLt.le)) (hRate l)
      obtain ⟨α,L,hα,hL,hsub⟩:=original_compact_tests E₀ S ρ hi b₀ s₀ hS (fun i j=>(hs₀' i j).1)
        ha hmin hB₀ hmax hΩ hcΩ hK hKΩ (actual F) (actual_analytic_entries F hF) l.val T hT hNZ
      exact ⟨fun U=>U.starProjection∈T,α,L,M,hα,hL,fun U hU=>hsub _ hU,hM⟩)
  have h₁ : ∀ᵐ x ∂ν,x∈Ω→ rankN (actual F x)=r:=by rw [ae_iff];simpa only [Classical.not_imp] using hR
  have h₂ : ∀ᵐ x ∂ν,x∈Ω→ intrinsic C μ g s e hδ hE p H (readMatrix (actual F x))=r:=by rw [ae_iff];simpa only [Classical.not_imp] using hglobal
  exact (h₁.and h₂).mono (fun x hx hxΩ=>⟨hx.1 hxΩ,hx.2 hxΩ⟩)
end MultiplicativeConvolutions.WeightedTypicalDifferential
