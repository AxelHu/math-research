import MultiplicativeConvolutions.FiniteProductZip
import MultiplicativeConvolutions.IndependentNoiseDisintegration

/-! The original addresses and spare coins retain their independent
product laws when the exact one-arm disintegrations are assembled. -/
noncomputable section
namespace MultiplicativeConvolutions.ProductSpareDisintegration
open Set Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open MultiplicativeConvolutions.FiniteProductZip
open MultiplicativeConvolutions.IndependentNoiseDisintegration
open scoped ENNReal

theorem product_of_resampled_arms {I : Type*} [Fintype I]
    {U V W : I→Type*} [∀ i,MeasurableSpace (U i)] [∀ i,MeasurableSpace (V i)]
    [∀ i,MeasurableSpace (W i)]
    (μ : ∀ i,Measure (U i)) (ρ : ∀ i,Measure (V i)) (P : ∀ i,Measure (W i))
    [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ρ i)]
    (e : ∀ i, U i×V i→W i) (he : ∀ i,Measurable (e i))
    (hP : ∀ i,P i=((μ i).prod (ρ i)).map (e i)) :
    Measure.pi P=((Measure.pi μ).prod (Measure.pi ρ)).map
      (fun p : (∀ i,U i)×(∀ i,V i)=>fun i=>e i (p.1 i,p.2 i)) := by
  let zip (p : (∀ i,U i)×(∀ i,V i)) (i : I) := (p.1 i,p.2 i)
  let eval (p : ∀ i,U i×V i) (i : I) := e i (p i)
  have hZip : Measurable zip := measurable_pi_lambda _ (fun i=>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hEval : Measurable eval := measurable_pi_lambda _ (fun i=>(he i).comp (measurable_pi_apply i))
  calc
    _ = Measure.pi (fun i=>((μ i).prod (ρ i)).map (e i)) := congrArg Measure.pi (funext hP)
    _ = (Measure.pi (fun i=>(μ i).prod (ρ i))).map eval :=
      (Measure.pi_map_pi (fun i=>(he i).aemeasurable)).symm
    _ = _ := by rw [←map_finite_product_zip μ ρ,Measure.map_map hEval hZip]; rfl

theorem actual_multiarm_conditional_resampling {I : Type*} [Fintype I]
    {X C L : I→Type*} [∀ i,MeasurableSpace (X i)] [∀ i,MeasurableSpace (C i)]
    [∀ i,MeasurableSpace (L i)]
    (μ : ∀ i,Measure (X i)) (ρ : ∀ i,Measure (C i)) (P : I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ρ i)]
    (label : ∀ i,X i→L i) (hl : ∀ i,Measurable (label i))
    (canonical : ∀ i,X i→ℝ) (hc : ∀ i,Measurable (canonical i))
    (noise : ∀ i,L i×C i→ℝ) (hn : ∀ i,Measurable (noise i))
    (hP : ∀ i,P i=((μ i).prod (ρ i)).map (fun p=>canonical i p.1+noise i (label i p.1,p.2)))
    (f : (I→ℝ)→ℝ≥0∞) (hf : Measurable f) :
    let cal (x : ∀ i,X i) (i : I) := label i (x i)
    let canon (x : ∀ i,X i) (i : I) := canonical i (x i)
    let spare (p : (∀ i,L i)×(∀ i,C i)) (i : I) := noise i (p.1 i,p.2 i)
    (∫⁻ y,f y ∂Measure.pi P) =
      ∫⁻ l,∫⁻ x,∫⁻ v,f (x+v) ∂((Measure.pi ρ).map (fun z=>spare (l,z)))
        ∂(condDistrib canon cal (Measure.pi μ) l) ∂((Measure.pi μ).map cal) := by
  intro cal canon spare
  let e (i : I) (p : X i×C i) := canonical i p.1+noise i (label i p.1,p.2)
  have he (i : I) : Measurable (e i) := ((hc i).comp measurable_fst).add
    ((hn i).comp (((hl i).comp measurable_fst).prodMk measurable_snd))
  have hCal : Measurable cal := measurable_pi_lambda _ (fun i=>(hl i).comp (measurable_pi_apply i))
  have hCanon : Measurable canon := measurable_pi_lambda _ (fun i=>(hc i).comp (measurable_pi_apply i))
  have hSpare : Measurable spare := measurable_pi_lambda _ (fun i=>(hn i).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))
  let G (p : (∀ i,X i)×(∀ i,C i)) (i : I) := e i (p.1 i,p.2 i)
  have hG : Measurable G := measurable_pi_lambda _ (fun i=>(he i).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hPG : Measure.pi P = ((Measure.pi μ).prod (Measure.pi ρ)).map G :=
    product_of_resampled_arms μ ρ P e he hP
  calc
    _ = ∫⁻ p, f (G p) ∂((Measure.pi μ).prod (Measure.pi ρ)) := by rw [hPG,lintegral_map hf hG]
    _ = _ := lintegral_conditional_independent_noise (Measure.pi μ) (Measure.pi ρ)
      cal hCal canon hCanon spare hSpare (fun p=>f p.2) (hf.comp measurable_snd)

end MultiplicativeConvolutions.ProductSpareDisintegration
