import ConditionalPowers.OriginalStoppedCylinder
import ConditionalPowers.OriginalStoppedTaylor
import ConditionalPowers.OriginalStopScale
import Mathlib.Tactic
noncomputable section
open Set Metric MeasureTheory Real
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalWitnessTaylor
open RealStopGeometry NormalizedWordOperator TransferStops OrdinaryStop PhysicalSimilarityCriterion
  StoppedAffineProduct LocalizedTail BandDeletion PhysicalBandDensity ClockComposition CylinderGain
variable {I:Type*} [Fintype I] {A T:I→Type*} [∀ i,MeasurableSpace (A i)]
    [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)]
    [∀ i,SecondCountableTopology (T i)] {ι V:Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
/-- Actual nonzero restricted source word in the transfer criterion. Its
Taylor point lies in the original rectangle, its differential is taken
there, and its inner frequency is exactly the scale of Proposition 4.2. -/
theorem choose (basis:OrthonormalBasis ι ℝ V):
    ∃ (φ:SchwartzMap V ℝ) (g:SchwartzMap V ℂ) (K₀:ℝ≥0∞),(∫ x,φ x)=1 ∧ K₀<∞ ∧ HasCompactSupport (g:V→ℂ) ∧
      (∀ z,‖z‖<1/4 ∨ 1<‖z‖ → g z=0) ∧ ∀ (μ:Measure (Addr A)) [IsProbabilityMeasure μ] (B:Set (Addr A))
      (L:∀ i,A i→T i→L[ℝ]T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i),
      (∀ i,Measurable (code i)) → (∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun n=>z (n+1)))) →
      ∀ (d:∀ i,A i→ℝ) (pad:∀ i,A i),(∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖) →
      ∀ R:ℝ,0≤R → (∀ z,‖eval code z‖≤R) → ∀ (j:ℕ) (u:ℝ),
      let t:=time j u
      let h:=exp (-t)
      let N₀:ℝ:=2^j
      let M:=N₀^(u/2)
      0≤t → ∀ (N:I→ℕ) (hN:∀ i x,t≤elapsed (d i) x (N i)) (w:Words A N),
      let ξ:=μ.map (eval code)
      let W:=read d (fun _=>t) N hN pad
      let C:=op L (exp t) N pad w
      μ (W ⁻¹' {w} ∩ B)≠0 → ∃ z∈B,W z=w ∧ C∈frames L d pad ∧
      ∀ (F:(∀ i,T i)→V) (dF:(∀ i,T i)→(∀ i,T i)→L[ℝ]V),Measurable F →
      ∀ K:ℝ,0≤K →
      (∀ x∈ball (eval code z) (h*(2*R+1)),HasFDerivAt F (dF x) x) →
      (∀ x∈ball (eval code z) (h*(2*R+1)),‖dF x-dF (eval code z)‖≤K*‖x-eval code z‖) →
      bandNorm (delta φ N₀) (ξ.map (F ∘ gword (fun i a y=>b i a+L i a y) N pad w))≤
        bandNorm (dilated (𝓕⁻ (g:V→ℂ)) (M^2)) (ξ.map ((dF (eval code z)).comp C))+
          K₀*ENNReal.ofReal (K*(2*R+1)^2)*ENNReal.ofReal (N₀^(-(1-2*u))) := by
  obtain ⟨φ,g,K₀,hone,hK₀,hg,hs,H⟩:=OriginalStoppedTaylor.choose (X:=Addr A) (E:=(∀ i,T i)) basis
  refine ⟨φ,g,K₀,hone,hK₀,hg,hs,?_⟩
  intro μ _ B L b code mc rec d pad hL R hR hr j u t h N₀ M ht N hN w ξ W C hw
  obtain ⟨⟨z,hz,eq⟩,fr,nC⟩:=OriginalStoppedCylinder.witnessed μ B L d pad hL t ht N hN w hw
  refine ⟨z,hz,eq,fr,?_⟩;intro F dF mF K hK hd hl
  change W z=w at eq
  let tail:=fun i=>drop (z i) ((W z i).1.val)
  have ec:eval code z=shift L b N pad w+h • C (eval code tail):=by
    have hh:=RealStopGeometry.split L b code rec d (fun _=>t) N hN pad z (exp t) (exp_pos t).ne'
    change eval code z=shift L b N pad (W z)+(exp t)⁻¹ • frame L (exp t) N pad (W z) (eval code tail) at hh
    rw [eq] at hh;change eval code z=shift L b N pad w+exp (-t) • C (eval code tail);rw [exp_neg];exact hh
  let s:=shift L b N pad w
  have eword:gword (fun i a y=>b i a+L i a y) N pad w=fun x=>s+h • C x:=funext (OriginalStoppedCylinder.actual L b N pad w t)
  have mcode:Measurable (eval code):=measurable_pi_lambda _ fun i=>(mc i).comp (measurable_pi_apply i)
  have mh:0<h:=exp_pos _
  have mN:0<N₀:=by dsimp [N₀];positivity
  have sc:=OriginalStopScale.identity j u
  change N₀*h=M^2 ∧ N₀*h^2=N₀^(-(1-2*u)) at sc
  rw [ec] at hd hl
  have step:=H μ (eval code) mcode R hR hr s C nC (eval code tail) (hr tail) h N₀ mh mN F dF mF K hK hd hl
  rw [←ec,sc.1] at step
  have mff:Measurable (fun x:(∀ i,T i)=>s+h • C x):=(continuous_const.add (continuous_const.smul C.continuous)).measurable
  have pull:ξ.map (F ∘ gword (fun i a y=>b i a+L i a y) N pad w)=μ.map (F ∘ (fun z=>s+h • C (eval code z))):=by
    rw [eword];exact Measure.map_map (mF.comp mff) mcode
  rw [pull]
  apply step.trans
  apply add_le_add le_rfl
  rw [←sc.2,ENNReal.ofReal_mul mN.le,ENNReal.ofReal_mul (mul_nonneg hK (sq_nonneg _))]
  apply le_of_eq;ac_rfl
#print axioms choose
end ConditionalPowers.OriginalWitnessTaylor
