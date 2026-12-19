import MultiplicativeConvolutions.ProperRankHyperplanes
import MultiplicativeConvolutions.GenuineTypicalBlocks
import MultiplicativeConvolutions.SublevelZeroRank
/-! The open full-row-rank locus of the actual differential exhausts the original product measure in the analytic domain. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalFullRankLocus
open Set MeasureTheory Module Matrix
open MultiplicativeConvolutions.ProperRankHyperplanes MultiplicativeConvolutions.ActualDifferentialRows
open MultiplicativeConvolutions.AnalyticActualDifferential MultiplicativeConvolutions.OriginalHighPlaneSublevel
open MultiplicativeConvolutions.SublevelZeroRank MultiplicativeConvolutions.OriginalSourceSupport
open MultiplicativeConvolutions.CompactSubtypeTransfer MultiplicativeConvolutions.EuclideanRankTest
open MultiplicativeConvolutions.EuclideanKernelProjection MultiplicativeConvolutions.CompactProjectionParameters
open MultiplicativeConvolutions.SourceClockBounds MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.OriginalRateKernelInvariant MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.GlobalAnalyticSublevel
variable {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ} (F : (I→ℝ)→Fin q→ℝ)
def full (Ω : Set (I→ℝ)):=Ω∩{x | LinearIndependent ℝ (differentialMatrix F x).row}
theorem full_open {Ω : Set (I→ℝ)} (hΩ : IsOpen Ω) (hF : AnalyticOnNhd ℝ F Ω) : IsOpen (full F Ω):=by
  have hc : ContinuousOn (differentialMatrix F) Ω:=continuousOn_pi.mpr (fun j=>continuousOn_pi.mpr
    (fun i=>(differentialMatrix_analytic hF j i).continuousOn))
  exact hc.isOpen_inter_preimage hΩ isOpen_setOf_linearIndependent
theorem rows_of_rank {x} (h : rankN (actual F x)=q) : LinearIndependent ℝ (differentialMatrix F x).row:=by
  let M:=differentialMatrix F x
  have hlin : M.mulVecLin=matrixLinear M:=by ext v j;rfl
  have hR : M.rank=q:=by
    change finrank ℝ M.mulVecLin.range=q
    rw [hlin,show M=readMatrix (actual F x) from (matrix_agrees F x).symm,rank_readMatrix,h]
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  simpa only [Fintype.card_fin,Set.finrank,←Matrix.rank_eq_finrank_span_row] using hR.symm
theorem almost_full {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
    (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (b s : ∀ i,Fin (m i)→ℝ) (hAff : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0<abs (s i j) ∧ abs (s i j)<1) (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(rawLaw (C i) (μ i)).support.Nontrivial)
    {Ω : Set (I→ℝ)} (hΩ : IsOpen Ω) (hcΩ : IsPreconnected Ω) (hF : AnalyticOnNhd ℝ F Ω) (hq : 0<q) (hk : q≤Fintype.card I)
    (hRank : ∀ U : Submodule ℝ (EuclideanSpace ℝ I),∃ x∈Ω,finrank ℝ (LinearMap.range ((actual F x).toLinearMap.domRestrict U))=min q (finrank ℝ U)) :
    ∀ᵐ x ∂Measure.pi (fun i=>rawLaw (C i) (μ i)),x∈Ω→x∈full F Ω := by
  classical
  let ν:=Measure.pi (fun i=>rawLaw (C i) (μ i))
  obtain ⟨a,W,ha,hW,hmin,hmax⟩:=bounds s hs
  let l:=q-1
  have hl : l<q:=by dsimp [l];omega
  have hj : Fintype.card (Fin q)=l+1:=by rw [Fintype.card_fin];dsimp [l];omega
  have hG:=open_null_of_compact_null ν hΩ (fun x=>rankN (actual F x)≠Fintype.card (Fin q)) (fun K hK hKΩ=>by
    obtain ⟨α,D,hα,_,hsub⟩:=original_high_plane_sublevel E C μ
      (fun i=>centered_infinite_of_original (C i) (μ i) (b i) (s i) (hAff i) (hp i) (hs i) (hn i)) b s hAff (fun i j=>(hs i j).1)
      ha hmin hW hmax hΩ hcΩ hK hKΩ (actual F) (actual_analytic_entries F hF) l (hl.trans_le hk) (fun U hU=>by
        obtain ⟨x,hx,he⟩:=hRank U;exact ⟨x,hx,he.symm ▸ lt_min hl hU⟩)
    have ht : l<finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ I)):=by rw [finrank_top,finrank_euclideanSpace];exact hl.trans_le hk
    exact bad_rank_null ν K (actual F) l hj α D hα (fun u hu hu'=>by
      simpa only [Submodule.starProjection_top,ContinuousLinearMap.comp_id] using hsub ⊤ ht u hu hu'))
  have haR : ∀ᵐ x ∂ν,x∈Ω → rankN (actual F x)=q:=by rw [ae_iff];simpa only [Classical.not_imp,Fintype.card_fin] using hG
  exact haR.mono fun x h hx=>⟨hx,rows_of_rank F (h hx)⟩
end MultiplicativeConvolutions.OriginalFullRankLocus
