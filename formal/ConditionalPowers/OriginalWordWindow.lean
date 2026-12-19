import ConditionalPowers.OriginalWitnessTaylor
import ConditionalPowers.OriginalWordCost
import Mathlib.Tactic
noncomputable section
open Set Metric MeasureTheory Real
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalWordWindow
open RealStopGeometry NormalizedWordOperator TransferStops OrdinaryStop PhysicalSimilarityCriterion
  StoppedAffineProduct LocalizedTail BandDeletion PhysicalBandDensity ClockComposition CylinderGain
variable {I:Type*} [Fintype I] {A T:I→Type*} [∀ i,MeasurableSpace (A i)]
    [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)]
    [∀ i,SecondCountableTopology (T i)] {ι V U:Type*} [MeasurableSpace U] [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

open OriginalWindowAverage BernoulliPrepend
/-- Direct one-window bound on the complete nonlinear weighted word
sum of the original criterion. The only analytic estimate to be
inserted is the physical integral of the *linear* band on each true
frame over this window, at a center in the original source rectangle. -/
theorem choose [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSingletonClass (A i)] (basis:OrthonormalBasis ι ℝ V):
    ∃ (φ:SchwartzMap V ℝ) (g:SchwartzMap V ℂ) (K₀ M₀:ℝ≥0∞),(∫ x,φ x)=1 ∧ K₀<∞ ∧ M₀<∞ ∧ HasCompactSupport (g:V→ℂ) ∧
      (∀ z,‖z‖<1/4 ∨ 1<‖z‖ → g z=0) ∧ ∀ (μ:Measure (Addr A)) [IsProbabilityMeasure μ] (B:Set (Addr A))
      (L:∀ i,A i→T i→L[ℝ]T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i),
      (∀ i,Measurable (code i)) → (∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun n=>z (n+1)))) →
      ∀ (d:∀ i,A i→ℝ) (pad:∀ i,A i),(∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖) →
      ∀ R:ℝ,0≤R → (∀ z,‖eval code z‖≤R) → ∀ (j:ℕ) (u:ℝ),
      let t:=time j u
      let h:=exp (-t)
      let N₀:ℝ:=2^j
      let M:=N₀^(u/2)
      0≤t → ∀ (N:I→ℕ) (hN:∀ i x,t≤elapsed (d i) x (N i)) (F:U×(∀ i,T i)→V),Measurable F →
      let ξ:=μ.map (eval code)
      let W:=read d (fun _=>t) N hN pad
      let T':=gword (fun i a y=>b i a+L i a y) N pad
      let m:=fun w=>μ (W ⁻¹' {w} ∩ B)
      let cost:=fun a:U=>∑ w:Words A N,m w*bandNorm (delta φ N₀) (ξ.map (fun x=>F (a,T' w x)))
      Measurable cost ∧ (∀ a,cost a≤M₀) ∧ ∀ (ν:Measure U),ν univ≤1 →
      ∀ (A':Set U),(∀ᵐ a ∂ν,a∈A') → ∀ (P:U→(∀ i,T i)→(∀ i,T i)→L[ℝ]V) (K:ℝ) (G:ℝ≥0∞),0≤K →
      (∀ a∈A',∀ z∈B,∀ x∈ball (eval code z) (h*(2*R+1)),HasFDerivAt (fun y=>F (a,y)) (P a x) x) →
      (∀ a∈A',∀ z∈B,∀ x∈ball (eval code z) (h*(2*R+1)),‖P a x-P a (eval code z)‖≤K*‖x-eval code z‖) →
      (∀ z∈B,∀ C'∈frames L d pad,
        (∫⁻ a,bandNorm (dilated (𝓕⁻ (g:V→ℂ)) (M^2)) (ξ.map ((P a (eval code z)).comp C')) ∂ν)≤G) →
      (∫⁻ a,cost a ∂ν)≤G+K₀*ENNReal.ofReal (K*(2*R+1)^2)*ENNReal.ofReal (N₀^(-(1-2*u))):=by
  classical
  obtain ⟨φ,g,K₀,hone,hK₀,hg,hs,H⟩:=OriginalWitnessTaylor.choose (A:=A) (T:=T) basis
  obtain ⟨M₀,hM₀,hφ⟩:=OriginalWordCost.kernel φ
  refine ⟨φ,g,K₀,M₀,hone,hK₀,hM₀,hg,hs,?_⟩
  intro μ _ B L b code mc rec d pad hL R hR hr j u t h N₀ M ht N hN F mF ξ W T' m cost
  let C:=op L (exp t) N pad
  have mcode:Measurable (eval code):=measurable_pi_lambda _ fun i=>(mc i).comp (measurable_pi_apply i)
  letI:IsProbabilityMeasure ξ:=Measure.isProbabilityMeasure_map mcode.aemeasurable
  have hN₀:0<N₀:=by dsimp [N₀];positivity
  have mT (w:Words A N):Measurable (T' w):=by
    have e:T' w=fun x=>shift L b N pad w+h • C w x:=funext (OriginalStoppedCylinder.actual L b N pad w t)
    rw [e];exact (continuous_const.add (continuous_const.smul (C w).continuous)).measurable
  obtain ⟨sum,hm,hcost,hBound⟩:=OriginalWordCost.words μ W (measurable_read ..) B ξ F mF (delta φ N₀) (hφ N₀ hN₀).1 T' mT
  refine ⟨hcost,fun a=>(hBound a).trans (hφ N₀ hN₀).2,?_⟩
  intro ν hν A' full P K G hK hd hl lin
  let error:=K₀*ENNReal.ofReal (K*(2*R+1)^2)*ENNReal.ofReal (N₀^(-(1-2*u)))
  apply source_average ν Finset.univ m _ (G+error) (fun w _=>(hm w).aemeasurable) _ sum
  intro w _ hw
  obtain ⟨z,hz,_,fr,est⟩:=H μ B L b code mc rec d pad hL R hR hr j u ht N hN w hw
  let q:=fun a:U=>bandNorm (dilated (𝓕⁻ (g:V→ℂ)) (M^2)) (ξ.map ((P a (eval code z)).comp (C w)))
  have one (a:U) (ha:a∈A'):bandNorm (delta φ N₀) (ξ.map (fun x=>F (a,T' w x)))≤q a+error:=
    est (fun y=>F (a,y)) (P a) (mF.comp (measurable_const.prodMk measurable_id)) K hK (hd a ha z hz) (hl a ha z hz)
  calc
    _≤∫⁻ a,q a+error ∂ν:=lintegral_mono_ae (full.mono one)
    _=(∫⁻ a,q a ∂ν)+error*ν univ:=by rw [lintegral_add_right q measurable_const,lintegral_const]
    _≤G+error:=add_le_add (lin z hz (C w) fr) ((mul_le_mul_right hν _).trans_eq (mul_one _))
#print axioms choose
end ConditionalPowers.OriginalWordWindow
