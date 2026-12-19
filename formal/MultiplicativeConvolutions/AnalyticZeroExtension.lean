import MultiplicativeConvolutions.OriginalDensityCover
import MultiplicativeConvolutions.ProperRankHyperplanes
/-! No global measurability of an arbitrary extension of F is assumed. Zero extension is measurable, analytic at every interior point, and leaves the actual differential and all localized conditional laws unchanged. -/
noncomputable section
namespace MultiplicativeConvolutions.AnalyticZeroExtension
open Set MeasureTheory Filter Topology
open MultiplicativeConvolutions.OriginalDensityCover MultiplicativeConvolutions.FirstGoodCylinders
open MultiplicativeConvolutions.RepresentativeDiscard MultiplicativeConvolutions.RootClockCylinders MultiplicativeConvolutions.ActualRenewalState
variable {I : Type*} [Fintype I] {q : ℕ}
theorem zero_extension {Ω : Set (I→ℝ)} (hΩ : IsOpen Ω) (F : (I→ℝ)→Fin q→ℝ) (hF : AnalyticOnNhd ℝ F Ω) :
    let G:=Ω.indicator F
    Measurable G ∧ AnalyticOnNhd ℝ G Ω ∧ ∀ x∈Ω,G x=F x ∧ fderiv ℝ G x=fderiv ℝ F x := by
  classical
  intro G
  have hex (x) (hx:x∈Ω) : G=ᶠ[𝓝 x] F:=Filter.Eventually.mono (hΩ.mem_nhds hx) (fun z hz=>indicator_of_mem hz F)
  refine ⟨measurable_of_restrict_of_restrict_compl hΩ.measurableSet ?_ ?_,fun x hx=>(hF x hx).congr (hex x hx).symm,fun x hx=>⟨indicator_of_mem hx F,(hex x hx).fderiv_eq⟩⟩
  · exact (show Ω.restrict G=Ω.restrict F from funext (fun x=>indicator_of_mem x.property _)) ▸ hF.continuousOn.restrict.measurable
  · rw [show Ωᶜ.restrict G=(fun _=>0) from funext (fun x=>indicator_of_notMem x.property F)]
    exact measurable_const
omit [Fintype I] in
theorem local_congr {m : I→ℕ} (k : ℕ→Path m→Key m) (P : Measure (Path m)) (O O' : Path m→V q) (S : Set (Path m))
    (h : localized k P O S) (he : ∀ z∈S,O z=O' z) : localized k P O' S := by
  obtain ⟨g,hu,hd,hc⟩:=h
  refine ⟨g,hu,hd,?_⟩
  intro t
  obtain ⟨hm,hpos,hh⟩:=hc t
  refine ⟨hm,hpos,?_⟩
  have heq : O=ᵐ[condition P (piece k g t)]O':=Measure.ae_smul_measure ((ae_restrict_iff' hm).2
    (hu.mono (fun z hz hzt=>he z (Eq.mp hz (mem_iUnion.mpr ⟨t,hzt⟩))))) _
  simpa only [Measure.map_congr heq] using hh
end MultiplicativeConvolutions.AnalyticZeroExtension
