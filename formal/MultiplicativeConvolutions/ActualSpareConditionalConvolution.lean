import MultiplicativeConvolutions.RevealedLabelSparseNoise
import MultiplicativeConvolutions.IndependentNoiseDisintegration

/-! Exact conditional canonical-plus-sparse disintegration of the
original one-arm law, tested against every measurable nonnegative
function. The conditioning is only on signed clocks and activation. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualSpareConditionalConvolution
open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.SparePairLaw
open MultiplicativeConvolutions.SpareLawResampling
open MultiplicativeConvolutions.RevealedLabelSparseNoise
open MultiplicativeConvolutions.IndependentNoiseDisintegration
open scoped ENNReal

variable {m : ℕ} {E : Set ℝ}

theorem actual_1d_spare_conditional_convolution (C : CodingData E m) (t s : Fin m→ℝ)
    (hC : ∀ i z,(C.S i).map z=t i+s i*z)
    (hs : ∀ i,0< |s i|) {ℓ : ℝ} (hℓ0 : 0<ℓ) (hℓ : ∀ i,ℓ≤clockDuration s i)
    (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (a b : Fin m) (hab : a≠b) (hProb : μ {a}=μ {b}) (hSlope : s a=s b)
    (f : ℝ→ℝ≥0∞) (hf : Measurable f) :
    let label := reveal s {i | i=a∨i=b}
    let canonical (w : ℕ→Fin m) := C.code (fun j=>canon a b (w j))
    let noise := labelNoise (Real.exp (-ℓ)) (t b-t a)
    (∫⁻ x,f x ∂rawLaw C μ)=
      ∫⁻ ω,∫⁻ x,∫⁻ v,f (x+v) ∂((law fair).map (fun z=>noise (ω,z)))
        ∂(condDistrib canonical label (law μ) ω) ∂((law μ).map label) := by
  intro label canonical noise
  have hLabel : Measurable label := measurable_reveal _ _
  have hCanon : Measurable canonical :=
    C.code_measurable.comp
      (measurable_pi_lambda _ (fun j=>(measurable_of_countable (canon a b)).comp (measurable_pi_apply j)))
  have hNoise : Measurable noise := measurable_labelNoise (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hℓ0)) _
  let P := (law μ).prod (law fair)
  let resample (p : (ℕ→Fin m)×(ℕ→Fin 2)) := canonical p.1+noise (label p.1,p.2)
  have hR : Measurable resample := (hCanon.comp measurable_fst).add
    (hNoise.comp ((hLabel.comp measurable_fst).prodMk measurable_snd))
  have hRaw : rawLaw C μ=P.map resample := by
    rw [actual_spare_pair_disintegration C t s hC hs hℓ0 hℓ μ a b hab hProb hSlope]
    refine congrArg (fun f=>P.map f) ?_
    funext p
    change _ = canonical p.1+labelNoise (Real.exp (-ℓ)) (t b-t a) (reveal s {i | i=a∨i=b} p.1,p.2)
    rw [labelNoise_reveal s hs hℓ]
    rfl
  let g (p : Calendar×ℝ) := f p.2
  have hg : Measurable g := hf.comp measurable_snd
  calc
    _ = ∫⁻ p, f (resample p) ∂P := by rw [hRaw,lintegral_map hf hR]
    _ = _ := lintegral_conditional_independent_noise (law μ) (law fair)
      label hLabel canonical hCanon noise hNoise g hg

end MultiplicativeConvolutions.ActualSpareConditionalConvolution
