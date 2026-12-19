import ConditionalPowers.StoppedAffineProduct
import ConditionalPowers.StoppedObservedAverage
import ConditionalPowers.StoppedActiveCells
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ConditionalPowers.OriginalStoppedAverage
open StoppedAffineProduct StoppedCellWeights StoppedActiveCells StoppedObservedAverage BandDeletion LocalizedTail
open ClockFrames ClockComposition OrdinaryStop TransferStops PrefixSimilarity PhysicalSimilarityCriterion
  BernoulliPrepend StoppedProductMixture StoppedDoubleDeletion
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)]

theorem average_product (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i)
    (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=b i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,A i→ℝ) (M : ℝ) (hM : 0<M) (N : I→ℕ)
    (hN : ∀ i x,Real.log M≤elapsed (d i) x (N i)) (pad : ∀ i,A i)

    {W V : Type*} [MeasurableSpace W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {J : Type*} [Fintype J] [DecidableEq J] (lab : Words A N→J) (h : Words A N→ℝ)
    (σ : Measure W) (hσ : σ univ≤1) (f : W×(∀ i,T i)→V) (hf : Measurable f)
    (τ : Measure (∀ i,T i)) [IsFiniteMeasure τ]
    (g : V→ℂ) (hg : Measurable g) (B : ℝ) (hB : ∀ x,‖g x‖≤B) (bound : ℝ≥0∞) :
    let E := fun x : Addr A=>fun i=>code i (x i)
    let μ := addressLaw p
    let ξ := μ.map E
    let Wd := read d (fun _=>Real.log M) N hN pad
    let pw := fun w=>μ.real (Wd ⁻¹' {w})
    let whole := fun w x=>shift L b N pad w+M⁻¹ • frame L M N pad w x
    τ≤ξ → (∀ w,0≤h w) → (∀ w,h w≤pw w) →
    (∀ j,(∫⁻ u,bandNorm (dilated g (M^2))
      (mixture (fun w : active lab h j=>kept lab pw h j w) τ
        (fun w x=>f (u,whole w.val x))) ∂σ)≤bound) →
    (∫⁻ u,bandNorm (dilated g (M^2)) (ξ.map fun x=>f (u,x)) ∂σ)≤
      bound+(∫⁻ z,‖g z‖ₑ)*(ENNReal.ofReal (∑ w,(pw w-h w))+(1-τ univ)) := by
  classical
  intro E μ ξ Wd pw whole hτ hh hle hA
  have hme : Measurable E := measurable_pi_lambda _ fun i=>(hE i).comp (measurable_pi_apply i)
  letI : IsProbabilityMeasure ξ := Measure.isProbabilityMeasure_map hme.aemeasurable
  let F := fun z : W×(Words A N×(∀ i,T i))=>f (z.1,whole z.2.1 z.2.2)
  have hw : Measurable (fun z : Words A N×(∀ i,T i)=>whole z.1 z.2) := by
    apply measurable_from_prod_countable_right
    intro w
    apply measurable_pi_lambda
    intro i
    let Lw := wordLinear (L i) (w i).1.val (complete N pad w i)
    have hc : Continuous (fun y : T i=>shift L b N pad w i + M⁻¹ • (M • Lw y)) := by fun_prop
    exact hc.measurable.comp (measurable_pi_apply i)
  have hF : Measurable F := hf.comp (measurable_fst.prodMk (hw.comp measurable_snd))
  have H (u : W) := mixture_law p L b code hE rec d M hM N hN pad (fun x=>f (u,x))
    (hf.comp (measurable_const.prodMk measurable_id))
  have hprob := mixture_law p L b code hE rec d M hM N hN pad (fun _=>(():Unit)) measurable_const
  have he (u : W) : ξ.map (fun x=>f (u,x))=mixture pw ξ (fun w x=>F (u,w,x)) := (H u).2.2
  simp_rw [he]
  apply StoppedObservedAverage.average σ hσ lab pw h hprob.1 hh hle hprob.2.1.le ξ τ hτ F hF g hg B hB (M^2) (sq_pos_of_pos hM) bound
  intro j
  change (∫⁻ u,bandNorm _ (mixture (kept lab pw h j) τ (fun w x=>f (u,whole w x))) ∂σ)≤bound
  simp_rw [supported lab pw h j]
  exact hA j

#print axioms average_product
end ConditionalPowers.OriginalStoppedAverage
