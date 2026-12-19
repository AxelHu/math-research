import MultiplicativeConvolutions.HeterogeneousAnnularDecay
import MultiplicativeConvolutions.CanonicalRateParameters
import MultiplicativeConvolutions.StateDiagonalEquivalence
import MultiplicativeConvolutions.OriginalStateDiscard

/-! The sparse process in the annular estimate is the spare factor
of the actual canonical h-blocks with positive original probabilities,
not an abstract arm or independently certified activation process. -/
noncomputable section
namespace MultiplicativeConvolutions.CanonicalSpareDecay
open Set Filter MeasureTheory Matrix
open MultiplicativeConvolutions.CanonicalRateParameters
open MultiplicativeConvolutions.CanonicalBlockModel
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.BlockedSpareResampling
open MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualBoundedFinalStates
open MultiplicativeConvolutions.StateDiagonalEquivalence
open MultiplicativeConvolutions.HeterogeneousAnnularDecay
open MultiplicativeConvolutions.AnnularEventMeasurability
open MultiplicativeConvolutions.ActualDifferentialRows
open MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.SourceClockBounds
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped Classical Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (b s : ∀ i,Fin (m i)→ℝ) (hAff : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  (u v : ∀ i,Fin (m i)) {h : ℕ} (hh : 1<h) {q : ℕ}

def bad (W : ℝ) (K : Set (I→ℝ)) (F : (I→ℝ)→Fin q→ℝ) (l k T : ℝ) (c : State I) :
    Set ((I→ℝ)×Path (fun i=>Fintype.card (Fin h→Fin (m i)))) :=
  if hc : valid W c then Prod.swap ⁻¹' annularEvent (fun i=>encodedSlope (h:=h) (s i))
    (fun i=>pairGap (b i) (s i) (u i) (v i)) (fun i=>encodedActive (u i) (v i) hh)
    K (differentialMatrix F) (diag c hc) l k T else ∅

include hAff in
theorem block_annular (hs : ∀ i j,0<abs (s i j) ∧ abs (s i j)<1)
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(rawLaw (C i) (μ i)).support.Nontrivial)
    (hgap : ∀ i,pairGap (b i) (s i) (u i) (v i)≠0)
    {a W : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (hW₀ : 0<W) (hW : ∀ i j,clockDuration (s i) j≤W)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hcΩ : IsPreconnected Ω) (hK : IsCompact K) (hKΩ : K⊆Ω)
    (F : (I→ℝ)→Fin q→ℝ) (hF : AnalyticOnNhd ℝ F Ω)
    (hrank : ∀ w : I→ℝ,‖w‖=1 → ∃ z∈Ω,∀ y : Fin q→ℝ,∃ x,w ⬝ᵥ x=0 ∧ fderiv ℝ F z x=y)
    (hFull : ∀ x∈K,LinearIndependent ℝ (differentialMatrix F x).row) {l k : ℝ} (hl : 0<l) :
    ∃ δ c M R₀ : ℝ,0<δ ∧ 0<c ∧ 0<M ∧ 1≤R₀ ∧ ∀ R≥R₀,∀ d : State I,valid ((h:ℝ)*W) d→
      MeasurableSet (bad b s u v hh ((h:ℝ)*W) K F (l*R) (k*R) (R^(-δ)) d) ∧
        ((sourceLaw C μ).prod (pathLaw (fun i=>encodedBlockMeasure h (μ i)))) (bad b s u v hh ((h:ℝ)*W) K F (l*R) (k*R) (R^(-δ)) d)≤
        ENNReal.ofReal (M*R^(-c)) := by
  let ρ := fun i=>encodedBlockMeasure h (μ i)
  let sm := fun i=>encodedSlope (h:=h) (s i)
  let Δ := fun i=>pairGap (b i) (s i) (u i) (v i)
  let G := fun i=>encodedActive (u i) (v i) hh
  have hq := mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha
  have hW' := mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) hW₀
  have hmin (i j) : (h:ℝ)*a≤clockDuration (sm i) j := block_time_min (s i) (fun j=>(hs i j).1) (hA i) j
  have hmax (i j) : clockDuration (sm i) j≤(h:ℝ)*W := block_time_max (s i) (fun j=>(hs i j).1) (hW i) j
  have hpos (i j) : 0<abs (sm i j) := blockSlope_ne_zero (s i) (fun j=>(hs i j).1) (decode j)
  have hg (i) : (ρ i).real (G i)ᶜ<1 := by
    rw [probReal_compl_eq_one_sub (Set.to_countable _).measurableSet]
    have hp' : 0<(ρ i).real (G i) := ENNReal.toReal_pos
      (encoded_active_positive_mass (μ i) (u i) (v i) (hp i _) (hp i _) hh).ne' (measure_ne_top _ _)
    linarith
  obtain ⟨δ,c,M,R₀,hδ,hc,hM,hR₀,H⟩ := original_annular E C μ hp hn b s hAff hs ha hA hW₀ hW
    hΩ hcΩ hK hKΩ F hF hrank hFull _ ρ sm hpos hq hmin hW'.le hmax Δ hgap G hg (A₁:=k) hl (Real.exp_pos ((h:ℝ)*W))
  refine ⟨δ,c,M,R₀,hδ,hc,hM,hR₀,fun R hR d hd=>?_⟩
  let L := diag d hd
  let B := annularEvent sm Δ G K (differentialMatrix F) L (l*R) (k*R) (R^(-δ))
  have hm : MeasurableSet B := measurable_annularEvent sm hpos hq hmin Δ G hΩ hK.isClosed hKΩ _
    (fun i j=>(differentialMatrix_analytic hF i j).continuousOn) L _ _ _
  have hbounds := diagonal_bounds d hd
  have he := H R hR L (hbounds.1.trans (Real.one_le_exp hW'.le)) hbounds.2
  rw [bad,dif_pos hd]
  refine ⟨measurable_swap hm,?_⟩
  haveI : IsProbabilityMeasure (pathLaw ρ) := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i=>law (ρ i))))
  haveI : IsProbabilityMeasure (sourceLaw C μ) := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i=>rawLaw (C i) (μ i))))
  have swapLaw := Measure.prod_swap (μ:=sourceLaw C μ) (ν:=pathLaw ρ)
  change ((sourceLaw C μ).prod (pathLaw ρ)) (Prod.swap ⁻¹' B)≤_
  rw [←Measure.map_apply measurable_swap hm,swapLaw]
  have hv := ENNReal.ofReal_le_ofReal he
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hv
end MultiplicativeConvolutions.CanonicalSpareDecay
