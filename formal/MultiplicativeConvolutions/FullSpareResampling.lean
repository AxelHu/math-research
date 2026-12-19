import MultiplicativeConvolutions.SpareInvolutionLaw
import MultiplicativeConvolutions.ActualSpareConditionalConvolution

/-! The original one-arm code law equals the law obtained by sampling
the canonical address and adding the true spare translation using
independent fair coins. The joint code-and-calendar law is preserved
whenever the revealed labels do not distinguish the two letters. -/
noncomputable section
namespace MultiplicativeConvolutions.FullSpareResampling
open Set MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.InfiniteSparseFourier
open MultiplicativeConvolutions.ActualSparseSpectrum
open MultiplicativeConvolutions.ActualSpareSeriesSplit
open MultiplicativeConvolutions.SpareInvolutionLaw
open MultiplicativeConvolutions.RevealedLabelSparseNoise
open MultiplicativeConvolutions.IndependentNoiseDisintegration
open ProbabilityTheory
open scoped ENNReal
open MultiplicativeConvolutions.GlobalAnalyticSublevel

variable {m : ℕ} {E : Set ℝ}

theorem actual_spare_involution_disintegration (C : CodingData E m) (t s : Fin m→ℝ)
    (hf : ∀ i z,(C.S i).map z=t i+s i*z)
    (hs : ∀ i,0< |s i|) {ℓ : ℝ} (hℓ0 : 0<ℓ) (hℓ : ∀ i,ℓ≤clockDuration s i)
    (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (τ : Equiv.Perm (Fin m)) (side : Fin m→Bool) (hProb : ∀ j,μ {τ j}=μ {j})
    (hSlope : ∀ j,s (τ j)=s j) (G : Set (Fin m)) [DecidablePred (·∈G)] (Δ : ℝ)
    (hΔ : ∀ i,t (orientedAltern τ side i)=t (orientedCanon τ side i)+(if i∈G then Δ else 0)) :
    rawLaw C μ = ((law μ).prod (law fair)).map
      (fun p : (ℕ→Fin m)×(ℕ→Fin 2)=>
        C.code (fun j=>orientedCanon τ side (p.1 j))+sparseSeries
          (sparseWeights s p.1 (Δ) {j | p.1 j∈G}) p.2) := by
  classical
  let P := (law μ).prod (law fair)
  let U (p : (ℕ→Fin m)×(ℕ→Fin 2)) := pickedWord (orientedCanon τ side) (orientedAltern τ side) p.1 p.2
  have hU : Measurable U := measurable_pick_involution τ side
  have hPair : P.map U=law μ := pickedWord_involution_law μ τ side hProb
  have H (p : (ℕ→Fin m)×(ℕ→Fin 2)) :
      C.code (U p)=C.code (fun j=>orientedCanon τ side (p.1 j))+sparseSeries
        (sparseWeights s p.1 (Δ) {j | p.1 j∈G}) p.2 :=
    code_exact_spare_split C t s hf hs hℓ0 hℓ (orientedCanon τ side) (orientedAltern τ side) G Δ
      (fun i=>by by_cases hi : side i <;> simp [orientedCanon,hi,hSlope])
      (fun i=>by by_cases hi : side i <;> simp [orientedAltern,hi,hSlope])
      hΔ p.1 p.2
  calc
    rawLaw C μ = (P.map U).map C.code := congrArg (fun p : Measure (ℕ→Fin m)=>p.map C.code) hPair.symm
    _ = P.map (C.code ∘ U) := Measure.map_map C.code_measurable hU
    _ = _ := congrArg (fun f=>P.map f) (funext H)

theorem full_1d_spare_conditional_convolution (C : CodingData E m) (t s : Fin m→ℝ)
    (hC : ∀ i z,(C.S i).map z=t i+s i*z)
    (hs : ∀ i,0< |s i|) {ℓ : ℝ} (hℓ0 : 0<ℓ) (hℓ : ∀ i,ℓ≤clockDuration s i)
    (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (τ : Equiv.Perm (Fin m)) (side : Fin m→Bool) (hProb : ∀ j,μ {τ j}=μ {j})
    (hSlope : ∀ j,s (τ j)=s j) (G : Set (Fin m)) [DecidablePred (·∈G)] (Δ : ℝ)
    (hΔ : ∀ i,t (orientedAltern τ side i)=t (orientedCanon τ side i)+(if i∈G then Δ else 0))
    (f : ℝ→ℝ≥0∞) (hf : Measurable f) :
    let label := reveal s G
    let canonical (w : ℕ→Fin m) := C.code (fun j=>orientedCanon τ side (w j))
    let noise := labelNoise (Real.exp (-ℓ)) Δ
    (∫⁻ x,f x ∂rawLaw C μ)=
      ∫⁻ ω,∫⁻ x,∫⁻ v,f (x+v) ∂((law fair).map (fun z=>noise (ω,z)))
        ∂(condDistrib canonical label (law μ) ω) ∂((law μ).map label) := by
  intro label canonical noise
  have hLabel : Measurable label := measurable_reveal _ _
  have hCanon : Measurable canonical :=
    C.code_measurable.comp
      (measurable_pi_lambda _ (fun j=>(measurable_of_countable (orientedCanon τ side)).comp (measurable_pi_apply j)))
  have hNoise : Measurable noise := measurable_labelNoise (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hℓ0)) _
  let P := (law μ).prod (law fair)
  let resample (p : (ℕ→Fin m)×(ℕ→Fin 2)) := canonical p.1+noise (label p.1,p.2)
  have hR : Measurable resample := (hCanon.comp measurable_fst).add
    (hNoise.comp ((hLabel.comp measurable_fst).prodMk measurable_snd))
  have hRaw : rawLaw C μ=P.map resample := by
    rw [actual_spare_involution_disintegration C t s hC hs hℓ0 hℓ μ τ side hProb hSlope G Δ hΔ]
    refine congrArg (fun f=>P.map f) ?_
    funext p
    change _ = canonical p.1+labelNoise (Real.exp (-ℓ)) Δ (reveal s G p.1,p.2)
    rw [labelNoise_reveal s hs hℓ]
  let g (p : Calendar×ℝ) := f p.2
  have hg : Measurable g := hf.comp measurable_snd
  calc
    _ = ∫⁻ p, f (resample p) ∂P := by rw [hRaw,lintegral_map hf hR]
    _ = _ := lintegral_conditional_independent_noise (law μ) (law fair)
      label hLabel canonical hCanon noise hNoise g hg

end MultiplicativeConvolutions.FullSpareResampling
